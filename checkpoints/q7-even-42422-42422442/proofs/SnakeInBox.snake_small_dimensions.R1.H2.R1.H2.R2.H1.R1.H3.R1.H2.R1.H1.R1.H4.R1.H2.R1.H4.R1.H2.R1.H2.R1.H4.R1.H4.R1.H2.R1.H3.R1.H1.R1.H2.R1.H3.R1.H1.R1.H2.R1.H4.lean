import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s33496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153060609606975724) (lf 8781388847497343172622) (lf 57349)) (node (lf 30239724216359) (lf 878301994170105896) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222026797) (lf 1008893184392413214) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585320401323098192) (lf 122605076447246) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 92919001325703) (lf 3162411) (lf 17181311024) (lf 92919001325703)) (node (lf 102815948431499) (lf 1135014320964337722) (lf 102815948431499) (lf 102815948431499)) (node (lf 1630403) (lf 9298059825442386935848) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1062965521677123622) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394321764486) (lf 3539297) (lf 855774093315112996) (lf 927828394321764486)) (node (lf 61027123585063) (lf 94567664042028) (lf 61027123585063) (lf 61027123585063)) (node (lf 129755929673868) (lf 1135012667535654958) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211047) (lf 1004417078864248894) (lf 7584211047) (lf 7584211047))) (node (node (lf 10330573028832560988180) (lf 100066498052150) (lf 1071961172301299772) (lf 10330573028832560988180)) (node (lf 31339772796967) (lf 7084306412609045069848) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 7822347338732888768584) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 140746615652360) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 17248952513) (lf 114359142055956) (lf 1597587)) (node (lf 31338833174565) (lf 927848737165393964) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356146207) (lf 7379562407478526738462) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925349) (lf 14966669354) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3309875) (lf 15838576700) (lf 1138699)) (node (lf 59926403964965) (lf 1008919579315667022) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 7600878308063751618604) (lf 15503794375) (lf 15503794375)) (node (lf 15638257833) (lf 1004400585250062384) (lf 15638257833) (lf 15638257833))) (node (node (lf 936845489248239752) (lf 3285391) (lf 1153022670817132582) (lf 936845489248239752)) (node (lf 91882494649641645491191848) (lf 123154966773806) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8191291231262545068174) (lf 8855274924974350483510) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957436235982) (lf 140753059438696) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1269907) (lf 116561319952468) (lf 1153055658179723332) (lf 1269907)) (node (lf 1515577) (lf 900803493190025240) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 1004393985495842824) (lf 1826967) (lf 1826967)) (node (lf 16980549845) (lf 6272631652368769122316) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10000375941) (lf 3293449) (lf 129753378816036) (lf 10000375941)) (node (lf 57728186064937) (lf 123156241842222) (lf 57728186064937) (lf 57728186064937)) (node (lf 105015911309471) (lf 7084324435803647606824) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315726437) (lf 15839518828) (lf 7315726437) (lf 7315726437))) (node (node (lf 147335430619140) (lf 3350935) (lf 17181573200) (lf 147335430619140)) (node (lf 90673421238059478307651596) (lf 83572547764248) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 8855301941074556616748) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 140751649767472) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876947) (lf 3391869) (lf 936842186350624810) (lf 10268876947)) (node (lf 1080969475564863632) (lf 1135009370343440442) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353743) (lf 9298239977124063477814) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488242360368) (lf 104462731952136) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1288063580369010710) (lf 878304192119652376) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12416639145) (lf 9297996766251510611992) (lf 12416639145) (lf 12416639145)) (node (lf 15101272265) (lf 14966423564) (lf 15101272265) (lf 15101272265)) (node (lf 17248985305) (lf 8560054939110678544396) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 107763548586026) (lf 11208351879)) (node (lf 128104447385737) (lf 1008913531129298998) (lf 128104447385737) (lf 128104447385737)) (node (lf 1441187619047669808) (lf 7822239234749645635624) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 1044957720103157796) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789794827) (lf 3375445) (lf 7010528450110397169700) (lf 43432789794827)) (node (lf 26941189349415) (lf 900806796556959774) (lf 26941189349415) (lf 26941189349415)) (node (lf 1925323) (lf 864791188308672558) (lf 1925323) (lf 1925323)) (node (lf 16980484331) (lf 140752455139384) (lf 16980484331) (lf 16980484331))) (node (node (lf 2080563219) (lf 89620399390744) (lf 1153019372953288752) (lf 2080563219)) (node (lf 12416606357) (lf 1008922874427998292) (lf 12416606357) (lf 12416606357)) (node (lf 1990867) (lf 9298113878533520130106) (lf 1990867) (lf 1990867)) (node (lf 141303419314385) (lf 747672308961034248) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1368227) (lf 878307491057238046) (lf 1368227) (lf 1368227)) (node (lf 34638576115755) (lf 9297915704756752678942) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 1044957718492545036) (lf 2056415) (lf 2056415)) (node (lf 1007723) (lf 1071933684510588940) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140754468897004) (lf 9002776797980024717326) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1008913530189774888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1423172670715281452) (lf 7084369466302363254814) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 193520556769360) (lf 1062972117136277518) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 92918464454789) (lf 3309867) (lf 17181327410) (lf 92918464454789)) (node (lf 837764100167843978) (lf 1080969474624847936) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681115941660810297348) (lf 9298239969427482083368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243913) (lf 1099000915765919782) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 97316511015049) (lf 3309923) (lf 1071946878650122276) (lf 97316511015049)) (node (lf 1450033) (lf 900814493138354220) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 1135017065582231598) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 1099000917376532542) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119307280490633) (lf 107214867136570) (lf 1071964470836232252) (lf 119307280490633)) (node (lf 93696104730989123407855654) (lf 774702701878804504) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974871) (lf 8855446071655795523656) (lf 974871) (lf 974871)) (node (lf 1675403390463279188) (lf 639588116927201292) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 6272631656766815633428) (lf 1409359877)) (node (lf 26940786663433) (lf 1008900885470511148) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576148511) (lf 7822320294045380313118) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 14161477688) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3522871) (lf 107764890763326) (lf 5033517067)) (node (lf 33538393350181) (lf 1080980469741125716) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503777927) (lf 9297978762848117375020) (lf 15503777927) (lf 15503777927)) (node (lf 15638241449) (lf 122607358148656) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403094675) (lf 3482023) (lf 1153035864956862502) (lf 10403094675)) (node (lf 97318390276241) (lf 864791193677463606) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712209) (lf 8265006136212335362102) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 1099008066416705644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550660251) (lf 131952335257712) (lf 12550660251) (lf 12550660251)) (node (lf 35737953443865) (lf 7084369463003828371480) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002143725928598) (lf 1004403881100640264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 974951) (lf 7010501415318493364236) (lf 974951) (lf 974951)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 97867675353126) (lf 13221666949)) (node (lf 101716168335525) (lf 837769590141796387) (lf 101716168335525) (lf 101716168335525)) (node (lf 105565935583390) (lf 8264916056523206393896) (lf 105565935583390) (lf 105565935583390)) (node (lf 7852630117) (lf 2097363) (lf 7852630117) (lf 7852630117))) (node (node (lf 11610988683) (lf 3506497) (lf 17181802604) (lf 11610988683)) (node (lf 95119232770189) (lf 900803498022076440) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 9298059827641410191404) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 1004407182454145074) (lf 16846250155) (lf 16846250155))) (node (node (lf 1253525) (lf 3359103) (lf 1098971775351881770) (lf 1253525)) (node (lf 11289668611578869858322) (lf 1008911879311720512) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16174948553) (lf 8855301948771138011194) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 130851011411976) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014032031887) (lf 927848735823216664) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581241) (lf 8265042148516679974936) (lf 1581241) (lf 1581241)) (node (lf 14564270233) (lf 1004396184787566604) (lf 14564270233) (lf 14564270233)) (node (lf 17248886969) (lf 792710504258076684) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 130853293113386) (lf 7305658333200028598407)) (node (lf 8560118009301034123428) (lf 900822184887795747) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197744817) (lf 7084387486198430908456) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 140751649669156) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105863866925062) (lf 3424599) (lf 8781415881189735350308) (lf 9961593105863866925062)) (node (lf 34637904994343) (lf 1134993977180651550) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906513099) (lf 1080963973643681838) (lf 15906513099) (lf 15906513099)) (node (lf 16175177957) (lf 122609505796156) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893319) (lf 89620802043934) (lf 855780690384879664) (lf 10268893319)) (node (lf 16443138197) (lf 1135030261064368224) (lf 16443138197) (lf 16443138197)) (node (lf 102762974726248130400632900) (lf 7600959383852160712768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014928) (lf 765686707470549000) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10773096719422698307588) (lf 954870333990141982) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 94905178124557991190806554) (lf 7084324430306089467934) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728667) (lf 1098994316951322636) (lf 1728667) (lf 1728667)) (node (lf 16980598971) (lf 8707800028486463782924) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1597573) (lf 210014909087806) (lf 882783596854083598) (lf 1597573)) (node (lf 127005875298439) (lf 837764099630121004) (lf 127005875298439) (lf 127005875298439)) (node (lf 1564735) (lf 8855256897381701435422) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909264) (lf 116008409333780) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110511187435657) (lf 3359023) (lf 127555697705016) (lf 110511187435657)) (node (lf 1053944578863022218) (lf 954873077803057219) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13490495621) (lf 927836086473179180) (lf 13490495621) (lf 13490495621)) (node (lf 13282160193960349040680) (lf 122606955495466) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 114908697043081) (lf 3309929) (lf 1153025969217847332) (lf 114908697043081)) (node (lf 35737416622121) (lf 1080958478233501740) (lf 35737416622121) (lf 35737416622121)) (node (lf 12322920481182758551566) (lf 1135023662652096558) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449731119) (lf 1062965524495695952) (lf 7449731119) (lf 7449731119))) (node (node (lf 7969822186296669536392) (lf 107215269789760) (lf 140753058463804) (lf 7969822186296669536392)) (node (lf 105015777091751) (lf 7379472332187444281368) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 8855446078252865290324) (lf 1777863) (lf 1777863)) (node (lf 2007283) (lf 93467883945996) (lf 2007283) (lf 2007283)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 93469494558756) (lf 4630618117)) (node (lf 57727112241161) (lf 1080971124496269356) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228341791) (lf 9298086841542593069086) (lf 4228341791) (lf 4228341791)) (node (lf 1990891) (lf 14161526846) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3359035) (lf 130854635290686) (lf 13624254603)) (node (lf 59927477755949) (lf 1080987066810892384) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874309) (lf 7822257251347178405932) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638012073) (lf 950373882396278832) (lf 15638012073) (lf 15638012073))) (node (node (lf 7748434236364146507923) (lf 3228021) (lf 7674638261661448142890) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 1080963975791640630) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 8265042165009354391606) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 140753864745076) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10335977612) (lf 138548129792067) (lf 10335977612) (lf 10335977612)) (node (lf 1405158271937216536) (lf 8855256894083166552088) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 5973385241) (lf 1044957718224109576) (lf 5973385241) (lf 5973385241)) (node (lf 2023655) (lf 8781388846397831544844) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 129753513033766) (lf 2617319431)) (node (lf 97318121824393) (lf 864791194952532022) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356260921) (lf 837761893560336424) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852564517) (lf 950356289404665892) (lf 7852564517) (lf 7852564517))) (node (node (lf 11611021453) (lf 3195205) (lf 6494001601647080685604) (lf 11611021453)) (node (lf 130304007577765) (lf 1080947483117223960) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 9298086849239174463532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792478765) (lf 116010825252920) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220741) (lf 3473791) (lf 8707718980185845383210) (lf 1220741)) (node (lf 92487031319406406267060242) (lf 954873081829687368) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16174948497) (lf 8265042167208377647162) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363505) (lf 6493992579054663139336) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 999903581552459918) (lf 1135014318682636312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288604825) (lf 8855446045267516456984) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 950360685840629772) (lf 761883) (lf 761883)) (node (lf 1153056760913395896) (lf 801717703512834060) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 40133852209157) (lf 3309861) (lf 101166881374256) (lf 40133852209157)) (node (lf 8560118009301034107016) (lf 927848738104918074) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 140750441922744) (lf 8855274917277769089064) (lf 140750441922744) (lf 140750441922744)) (node (lf 6912794663) (lf 1004399485067329574) (lf 6912794663) (lf 6912794663))) (node (node (lf 113809185431687) (lf 3440987) (lf 7674638258362913259556) (lf 113809185431687)) (node (lf 61027123601455) (lf 837761899331797032) (lf 61027123601455) (lf 61027123601455)) (node (lf 15906463885) (lf 927843783054671918) (lf 15906463885) (lf 15906463885)) (node (lf 16980484325) (lf 129757338239036) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671546503) (lf 107213659177000) (lf 1071953475719888944) (lf 10671546503)) (node (lf 16443023509) (lf 6715326495137909162008) (lf 16443023509) (lf 16443023509)) (node (lf 134704470204565) (lf 8265069192104676802624) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818463007429755056) (lf 792708305234821128) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10773348923200854310916) (lf 1134996726899245086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 138001528610987) (lf 8264916051025648255006) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126021966727823514) (lf 14966439950) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2072701) (lf 6493920524759159963662) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597575) (lf 17249050849) (lf 1153025967741452302) (lf 1597575)) (node (lf 8486322021408760414342) (lf 864785697394393132) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592315) (lf 7822257243650597011486) (lf 4362592315) (lf 4362592315)) (node (lf 942183) (lf 14161313828) (lf 942183) (lf 942183))) (node (node (lf 7379382255801213173892) (lf 3244337) (lf 12751192124) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 1080973872671359048) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 1135001672419229740) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 1062972119015325738) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 936828446616682632) (lf 3244397) (lf 8560081975002093977638) (lf 936828446616682632)) (node (lf 62125695672361) (lf 105562780467246) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405666967695) (lf 7084387493895012302902) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080995317913796814) (lf 140751650029648) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080595987) (lf 113262785069134) (lf 8560172060188781084734) (lf 2080595987)) (node (lf 9076653869361651925158) (lf 9297933715856727310360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023635) (lf 1004380791356112904) (lf 2023635) (lf 2023635)) (node (lf 2072821) (lf 104463000387596) (lf 2072821) (lf 2072821)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 11006345252) (lf 9463472261)) (node (lf 31338833158153) (lf 109962102112302) (lf 31338833158153) (lf 31338833158153)) (node (lf 4228243487) (lf 9298239963929923944478) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 14966980688) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3195197) (lf 129755526299716) (lf 13624500363)) (node (lf 59926403915789) (lf 1135039060579942512) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 7379562415175108132908) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 1071972721602969648) (lf 7449960491) (lf 7449960491))) (node (node (lf 10182981044251920580612) (lf 3449251) (lf 1153018273038991402) (lf 10182981044251920580612)) (node (lf 132504104607889) (lf 927843787484020794) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174948559) (lf 8855392018564662329398) (lf 16174948559) (lf 16174948559)) (node (lf 62129454063665) (lf 93467615510536) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10335977612) (lf 107212584632344) (lf 10335977612) (lf 10335977612)) (node (lf 1515703) (lf 7600896311467144855576) (lf 1515703) (lf 1515703)) (node (lf 15101272277) (lf 140752454746120) (lf 15101272277) (lf 15101272277)) (node (lf 17249001717) (lf 6789167508031340363788) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 97867943788586) (lf 10134560903)) (node (lf 97318121808009) (lf 927848737836482614) (lf 97318121808009) (lf 97318121808009)) (node (lf 11806208975238779568176) (lf 6863008542915004121128) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 116009483075620) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155205) (lf 3424585) (lf 1153012775078117412) (lf 1155205)) (node (lf 1062946280693907620) (lf 86871082647582) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262142083443753096) (lf 8855446056262632734764) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944845590572) (lf 1062965522885083192) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1237015) (lf 13086605347) (lf 8707800044979138199594) (lf 1237015)) (node (lf 12550824083) (lf 954876380364570702) (lf 12550824083) (lf 12550824083)) (node (lf 696403) (lf 8855364999165921312826) (lf 696403) (lf 696403)) (node (lf 132507057856689) (lf 8707601867903835865096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 319523) (lf 819744752982736926) (lf 319523) (lf 319523)) (node (lf 1531963) (lf 6862945487022662680606) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 950363984375562252) (lf 614427) (lf 614427)) (node (lf 2056315) (lf 882782497342455820) (lf 2056315) (lf 2056315)))) (node (node (node (lf 79791760605869319544422404) (lf 3227943) (lf 114361021104176) (lf 79791760605869319544422404)) (node (lf 90068884532267570048622626) (lf 1080971125435793466) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 565315) (lf 7600959370658021179432) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 122606687060006) (lf 15638257831) (lf 15638257831))) (node (node (lf 711647915559436422) (lf 3440993) (lf 1153018272636338212) (lf 711647915559436422)) (node (lf 61026049810471) (lf 954855489643642920) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906414733) (lf 1135009369000722478) (lf 15906414733) (lf 15906414733)) (node (lf 9298240007368016167084) (lf 134155384815676) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 10939924526) (lf 1153051258790969392) (lf 1253401)) (node (lf 134152365310100) (lf 6346436649659320827928) (lf 134152365310100) (lf 134152365310100)) (node (lf 9002984002601856041108) (lf 9298113881832055013440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662515) (lf 8707691939896383438856) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611185285) (lf 878296496611885096) (lf 11611185285) (lf 11611185285)) (node (lf 1126004372998078634) (lf 837756396002197534) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843423) (lf 1004399483456716814) (lf 1843423) (lf 1843423)) (node (lf 14020088513050138345532) (lf 104463134605326) (lf 14020088513050138345532) (lf 14020088513050138345532)))))) (node (node (node (node (node (lf 155653) (lf 140754468946164) (lf 747675607495917582) (lf 155653)) (node (lf 88858040197222780681601030) (lf 878304193193394216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723839311931) (lf 1080950779504082974) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585320401323098192) (lf 1004407180038225934) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110511187370119) (lf 3195179) (lf 101167015591986) (lf 110511187370119)) (node (lf 129205167038635) (lf 900825489529700416) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663171) (lf 9298113868637915480104) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1062972118746890278) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394254614662) (lf 3162467) (lf 936838887815741476) (lf 927828394254614662)) (node (lf 61026049777679) (lf 819749699845537836) (lf 61026049777679) (lf 61026049777679)) (node (lf 129756332327052) (lf 954873077803057198) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129856897103) (lf 1044957721847988286) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10330573028832560988168) (lf 100065222352950) (lf 140750239547452) (lf 10330573028832560988168)) (node (lf 34638441930791) (lf 7379454317788934766616) (lf 34638441930791) (lf 34638441930791)) (node (lf 679959) (lf 8265069196502723313736) (lf 679959) (lf 679959)) (node (lf 68727329415253) (lf 7231979435594699227144) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 127553281785876) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 954857689941966892) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592303) (lf 8855301933377975222302) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 14161412144) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3359031) (lf 15972810812) (lf 1006739467)) (node (lf 33538124898317) (lf 1080977173353726030) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512007) (lf 7822239236948668891180) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 950360688256548912) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1204243) (lf 3342703) (lf 882796790993616934) (lf 1204243)) (node (lf 11216124826914795126824) (lf 131951059927086) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8781650092566125297806) (lf 9297996782744185028662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407344877774) (lf 1071986467847127148) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1269899) (lf 123156242235488) (lf 1153052360450097232) (lf 1269899)) (node (lf 35737953558569) (lf 1008889885857529880) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 1004396184519131144) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 6493992581253686394892) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074117765) (lf 3326217) (lf 17181212708) (lf 11074117765)) (node (lf 57727649128457) (lf 123158389325870) (lf 57727649128457) (lf 57727649128457)) (node (lf 864796144299327646) (lf 7379472340983537303592) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7852597349) (lf 15973638254) (lf 7852597349) (lf 7852597349))) (node (node (lf 147337511018500) (lf 3375425) (lf 129757942218856) (lf 147337511018500)) (node (lf 97318390292645) (lf 819738704729260056) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 9298023798844391161900) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 140752455073840) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220755) (lf 3416479) (lf 1044928579018129450) (lf 1220755)) (node (lf 1080969475564830864) (lf 900825488254632000) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 123709085573265) (lf 7379562422871689527354) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312604388730732592) (lf 114358336749576) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1288063580369010702) (lf 878307490654584856) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12416639129) (lf 7379562404179991855128) (lf 12416639129) (lf 12416639129)) (node (lf 1843417) (lf 950349690724188172) (lf 1843417) (lf 1843417)) (node (lf 17248985273) (lf 8707628891700623392780) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 114360618450986) (lf 13355835527)) (node (lf 128105521225897) (lf 1135014320695902262) (lf 128105521225897) (lf 128105521225897)) (node (lf 1441187618913452080) (lf 8264961092519480180776) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547845) (lf 1062965521542905892) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750407) (lf 3391829) (lf 7674611236765148987428) (lf 25840603750407)) (node (lf 34637904994347) (lf 954849992085504030) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663115) (lf 900819985864507438) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 122608297689148) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3691241495) (lf 83572547936280) (lf 828759092486406192) (lf 3691241495)) (node (lf 16443187379) (lf 1080980468466057300) (lf 16443187379) (lf 16443187379)) (node (lf 1728659) (lf 8855446063959214129210) (lf 1728659) (lf 1728659)) (node (lf 141303419314353) (lf 8560036922513145774088) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1400995) (lf 900809546275553310) (lf 1400995) (lf 1400995)) (node (lf 94905178124558541550665770) (lf 774706000413687838) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826971) (lf 1062965519932293132) (lf 1826971) (lf 1826971)) (node (lf 1007675) (lf 140746884087820) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1106053) (lf 7986864191) (lf 7231916388498450808846) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 819749693805658147) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11658900736126696767532) (lf 7379517371482252951582) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 123709958062288) (lf 1071979316391034894) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 110510650499205) (lf 3326251) (lf 12348522552) (lf 110510650499205)) (node (lf 1053944578930204834) (lf 1135012670153392192) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 11953940565910645915652) (lf 819749693805674540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454227529) (lf 140752454991910) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 114908697059465) (lf 3342691) (lf 140748494700580) (lf 114908697059465)) (node (lf 26941189365801) (lf 927836090902626348) (lf 26941189365801) (lf 26941189365801)) (node (lf 61028197556239) (lf 1008919572671741998) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960527) (lf 140752455188542) (lf 7449960527) (lf 7449960527))) (node (node (lf 828746454143238280) (lf 105562780467235) (lf 140750642249788) (lf 828746454143238280)) (node (lf 93696104730989123407855638) (lf 6715389545532692463640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557378146326) (lf 9298239987019668127816) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 13724936101522781798484) (lf 666609714691473420) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 738671706776043540) (lf 2483101701)) (node (lf 57727649128487) (lf 1008900880973979692) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228341815) (lf 8265042151815214858270) (lf 4228341815) (lf 4228341815)) (node (lf 1990887) (lf 14966784056) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3178809) (lf 114361960628286) (lf 9597722763)) (node (lf 26941055082509) (lf 1080980471888609364) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486430125394151096454) (lf 7084387488397454164012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145161) (lf 1004407182319927344) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013707411) (lf 3506545) (lf 6789194546121779052586) (lf 12013707411)) (node (lf 132503030833321) (lf 900819990696493110) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750412361) (lf 8855301946572114755638) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 140753327775852) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12550627475) (lf 131951059927107) (lf 12550627475) (lf 12550627475)) (node (lf 11511056563710617518104) (lf 7379517368183718068248) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777753) (lf 116007604027400) (lf 1777753) (lf 1777753)) (node (lf 974903) (lf 7674584201973245181964) (lf 974903) (lf 974903)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 101166210285606) (lf 13221798021)) (node (lf 92919941079177) (lf 837769597188259894) (lf 92919941079177) (lf 92919941079177)) (node (lf 105565935550622) (lf 8855211866882985787432) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315693637) (lf 2097375) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155211) (lf 3522881) (lf 17181818990) (lf 1155211)) (node (lf 130303739125925) (lf 927825095786348568) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 7822347323339725979692) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 1044957721042681906) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295441557) (lf 3383707) (lf 140748897353770) (lf 14295441557)) (node (lf 11289920815357227327522) (lf 1080969473349779520) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14027399313) (lf 9298023806540972556346) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107185) (lf 17180983304) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 105014031999119) (lf 954870333587488792) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416524441) (lf 9298059816646293913624) (lf 12416524441) (lf 12416524441)) (node (lf 1777817) (lf 950356287794053132) (lf 1777817) (lf 1777817)) (node (lf 17248755897) (lf 7010555458514021908492) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1122313) (lf 3195173) (lf 134151828045866) (lf 1122313)) (node (lf 8560081976655523119240) (lf 900822190994817082) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197695665) (lf 7379535391378320605224) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449944167) (lf 140752454975524) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 3490135) (lf 1153014974101405732) (lf 87420906365067)) (node (lf 26941189316623) (lf 774711504548495400) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027415693) (lf 1135007169977434158) (lf 14027415693) (lf 14027415693)) (node (lf 16980517101) (lf 127557509644348) (lf 16980517101) (lf 16980517101))) (node (node (lf 12282175639) (lf 86871082819614) (lf 936845484885508144) (lf 12282175639)) (node (lf 12416491669) (lf 1135039057157390448) (lf 12416491669) (lf 12416491669)) (node (lf 102762089264516544363790356) (lf 7822320312737077985344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014896) (lf 7010528434717234380808) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10773348923201055662114) (lf 1008913529518686238) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 105015911276715) (lf 7379472335485979164702) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 1099000914021089292) (lf 2056395) (lf 2056395)) (node (lf 16846315707) (lf 1153035863212032012) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138823) (lf 210014640652350) (lf 1044913185855340558) (lf 1138823)) (node (lf 819747502366670982) (lf 837764093187670060) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356244535) (lf 9297978755151535980574) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 1004407180440879124) (lf 843877) (lf 843877))) (node (node (lf 110512261177481) (lf 3457327) (lf 129754720993336) (lf 110512261177481)) (node (lf 1417261) (lf 954873085252239432) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 954857684640055340) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 1004407181917274154) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114910844559501) (lf 3342697) (lf 1153051257985663012) (lf 114910844559501)) (node (lf 62125695688745) (lf 1135001673762045996) (lf 62125695688745) (lf 62125695688745)) (node (lf 12322920481182758518798) (lf 1080987063388209198) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 110620845065368920025317422) (lf 1062972121565462608) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 972878684850667656) (lf 109960827043907) (lf 140753326932028) (lf 972878684850667656)) (node (lf 105015642841255) (lf 7600833261072361553944) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023641) (lf 9298239993616737894484) (lf 2023641) (lf 2023641)) (node (lf 16980549875) (lf 96766418878476) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 96768029491236) (lf 2483200005)) (node (lf 31339370061861) (lf 107214597963822) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638307647519) (lf 8855392005370522796062) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925315) (lf 14966833214) (lf 1925315) (lf 1925315))) (node (node (lf 10403045515) (lf 3391803) (lf 134153170223166) (lf 10403045515)) (node (lf 59926672416781) (lf 1080987063388209219) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 8264979109117012951084) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855486620552901755048) (lf 1044957720908464176) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1220629) (lf 3277173) (lf 8560081977201117233194) (lf 1220629)) (node (lf 106114751733905) (lf 1135007171320184886) (lf 106114751733905) (lf 106114751733905)) (node (lf 1513271052884099144) (lf 9298059833138968330294) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 62129722695761) (lf 76974940848136) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10335977612) (lf 138551552508028) (lf 10335977612) (lf 10335977612)) (node (lf 12953526455) (lf 9297978751853001097240) (lf 12953526455) (lf 12953526455)) (node (lf 6510288969) (lf 1062965519663857672) (lf 6510288969) (lf 6510288969)) (node (lf 2023607) (lf 1153011673955860492) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2617368583) (lf 3293461) (lf 130853024677926) (lf 2617368583)) (node (lf 128104984289447) (lf 900819985864507427) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356260913) (lf 900812289283047464) (lf 35738356260913) (lf 35738356260913)) (node (lf 6778560549) (lf 1004399484933111844) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187981) (lf 3260741) (lf 747687702123823140) (lf 1187981)) (node (lf 130304007577741) (lf 1134990678645768216) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560226109437932765320) (lf 8265096202707324796972) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930605) (lf 122607895019576) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295408773) (lf 3506559) (lf 8781505956480817807402) (lf 14295408773)) (node (lf 12550856883) (lf 1008916277358231624) (lf 12550856883) (lf 12550856883)) (node (lf 123709085524113) (lf 8855337977568157040698) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507191877809) (lf 6789140484234552836104) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 999903581552427150) (lf 774708756708950046) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953526441) (lf 6346436652957855711262) (lf 12953526441) (lf 12953526441)) (node (lf 680011) (lf 1004403881369075724) (lf 680011) (lf 680011)) (node (lf 1108019664322756792) (lf 828739301277106188) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 40134926082057) (lf 3326245) (lf 11811651632) (lf 40134926082057)) (node (lf 1400875) (lf 954870335869190202) (lf 1400875) (lf 1400875)) (node (lf 140750441922736) (lf 9297996775047603634216) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040927463) (lf 1004400584578973734) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124972175) (lf 3318163) (lf 8560081973902582349860) (lf 113810124972175)) (node (lf 61026184060943) (lf 864783497096069160) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906513093) (lf 954865381221548078) (lf 15906513093) (lf 15906513093)) (node (lf 139104127590573) (lf 130856044576828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12282224791) (lf 94568939913260) (lf 140749300006960) (lf 12282224791)) (node (lf 101167016476820) (lf 6862900447727854010392) (lf 101167016476820) (lf 101167016476820)) (node (lf 1098997070630109380) (lf 8855365002464456196160) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1990771) (lf 8560081958509419560968) (lf 1990771) (lf 1990771))) (node (node (lf 11611218085) (lf 1135014319085289502) (lf 11611218085) (lf 11611218085)) (node (lf 102816351084699) (lf 8855211861385427648542) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 1004392886386851854) (lf 6510321749) (lf 6510321749)) (node (lf 68727329366077) (lf 666610814203101198) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1204363) (lf 17249050817) (lf 93468420816916) (lf 1204363)) (node (lf 1035927981061849222) (lf 864785690951942188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356211759) (lf 8264979101420431556638) (lf 35738356211759) (lf 35738356211759)) (node (lf 942187) (lf 14966620196) (lf 942187) (lf 942187))) (node (node (lf 7379454313395251101828) (lf 3326257) (lf 13153894460) (lf 7379454313395251101828)) (node (lf 59926672416811) (lf 1135017068199903304) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302198343) (lf 6863008545114027376684) (lf 5302198343) (lf 5302198343)) (node (lf 16175145191) (lf 1071979318270083114) (lf 16175145191) (lf 16175145191))) (node (node (lf 7674638247921714299016) (lf 3260781) (lf 1153018272770555942) (lf 7674638247921714299016)) (node (lf 62126769446957) (lf 109960827043886) (lf 62126769446957) (lf 62126769446957)) (node (lf 113813078204559) (lf 7379535399074901999670) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957436268774) (lf 140752455336016) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 2080595979) (lf 116557896908835) (lf 8560226103384309628990) (lf 2080595979)) (node (lf 9076653869361651925142) (lf 819738698689396760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 14161084424) (lf 1728663) (lf 1728663)) (node (lf 2007269) (lf 127552744914956) (lf 2007269) (lf 2007269)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 104464611000356) (lf 10000343173)) (node (lf 57728185999397) (lf 109964249595950) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691405495) (lf 774711497971826728) (lf 106115691405495) (lf 106115691405495)) (node (lf 1597603) (lf 15570985064) (lf 1597603) (lf 1597603))) (node (node (lf 7453250302387237781643) (lf 3244349) (lf 17181474884) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 711652313672171544) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135164195684672269221896) (lf 7600923344060025405484) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 1071979318672736304) (lf 16040960235) (lf 16040960235))) (node (node (lf 1243039678052057092) (lf 3187075) (lf 828755793951522858) (lf 1243039678052057092)) (node (lf 864788446778294416) (lf 954865385248292922) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14027448465) (lf 9298113876334496874550) (lf 14027448465) (lf 14027448465)) (node (lf 13577312605488510992464) (lf 96766150443016) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1212556) (lf 819744752580083736) (lf 1212556) (lf 1212556)) (node (lf 106115288719513) (lf 7822257240352062128152) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368585) (lf 1004380791624548364) (lf 14564368585) (lf 14564368585)) (node (lf 17249001705) (lf 765688906493804556) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 101166478721066) (lf 11208302727)) (node (lf 128104984289445) (lf 954863187500105782) (lf 128104984289445) (lf 128104984289445)) (node (lf 11806208975238779568176) (lf 7084369471799921393704) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 122606552842276) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988677) (lf 3359055) (lf 6494019616045590200356) (lf 11610988677)) (node (lf 1062946280693907596) (lf 819742003264143390) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1663051) (lf 9298167914032467279916) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 1062972119954849848) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080579607) (lf 107214597963811) (lf 1153035865225297962) (lf 2080579607)) (node (lf 16308986035) (lf 1008919575893114958) (lf 16308986035) (lf 16308986035)) (node (lf 680003) (lf 9298086856935755857978) (lf 680003) (lf 680003)) (node (lf 141303419347153) (lf 1153011673687425032) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 352291) (lf 878301993499017246) (lf 352291) (lf 352291)) (node (lf 34638710399027) (lf 7084306415907579953182) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007643) (lf 1004407179904008204) (lf 1007643) (lf 1007643)) (node (lf 1024123) (lf 936825693676208140) (lf 1024123) (lf 1024123)))) (node (node (node (lf 84122371432583) (lf 3260711) (lf 127555160834096) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 1135009369000722467) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 581699) (lf 7822320299542938452008) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 1004407181648838694) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600770206283894702214) (lf 3473761) (lf 828752495416639524) (lf 7600770206283894702214)) (node (lf 34637770743823) (lf 1008898685172187176) (lf 34637770743823) (lf 34637770743823)) (node (lf 129756332376260) (lf 900825483422728238) (lf 129756332376260) (lf 129756332376260)) (node (lf 1957999) (lf 17181597756) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 9664225326) (lf 1062950674377441336) (lf 31337759285257)) (node (lf 134152767963284) (lf 756688303369289752) (lf 134152767963284) (lf 134152767963284)) (node (lf 1098995421161226388) (lf 8855446067257749012544) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 882780298319200264) (lf 16577880243) (lf 16577880243))) (node (node (lf 15369347237) (lf 92369915854888) (lf 15369347237) (lf 15369347237)) (node (lf 1126004372998078618) (lf 864777994169073694) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827023) (lf 1004400582968360974) (lf 1827023) (lf 1827023)) (node (lf 141304224768237) (lf 127552879132686) (lf 141304224768237) (lf 141304224768237)))))) (node (node (node (node (node (lf 155655) (lf 140754468946156) (lf 7231889366900686536718) (lf 155655)) (node (lf 88859811120685952419553314) (lf 900812289282998307) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 68723570860077) (lf 1134993975837835294) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520556802136) (lf 1004417075643023374) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 110512261111943) (lf 3244331) (lf 11945869362) (lf 110512261111943)) (node (lf 129204227498123) (lf 927848738507571264) (lf 129204227498123) (lf 129204227498123)) (node (lf 1613893) (lf 8855446054063609479208) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1071979318001647654) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 3195235) (lf 1044925280483246116) (lf 79724190736521)) (node (lf 61027123585039) (lf 837764098355052588) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 1008916274136809518) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1062972120357503038) (lf 7584211023) (lf 7584211023))) (node (node (lf 10330573028832560971784) (lf 107214598701110) (lf 936856480001851452) (lf 10330573028832560971784)) (node (lf 34638307680295) (lf 8855193843688383250456) (lf 34638307680295) (lf 34638307680295)) (node (lf 974919) (lf 8855392028460266979400) (lf 974919) (lf 974919)) (node (lf 68727329300565) (lf 8560145008904202862600) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1089541) (lf 141303419248833) (lf 129752305074196) (lf 1089541)) (node (lf 57727112241189) (lf 954870334929666092) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592287) (lf 9298023791147809767454) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 14966718512) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3424567) (lf 16375513148) (lf 2885787659)) (node (lf 59927477723179) (lf 1135020368882270286) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503843527) (lf 8264961094718503436332) (lf 15503843527) (lf 15503843527)) (node (lf 16175145189) (lf 1004403883784994864) (lf 16175145189) (lf 16175145189))) (node (node (lf 3422724115) (lf 3375473) (lf 140748628918310) (lf 3422724115)) (node (lf 11216124835161333661736) (lf 138548129792046) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8781650092566125265038) (lf 7379562420672666271798) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 1071986468652433516) (lf 1974385) (lf 1974385))) (node (node (lf 1532059) (lf 123154966773827) (lf 1532059) (lf 1532059)) (node (lf 35737953558553) (lf 1134990677302951960) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 1004399483054063624) (lf 1630359) (lf 1630359)) (node (lf 974963) (lf 6789140486433576091660) (lf 974963) (lf 974963)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 93469628776486) (lf 13221601413)) (node (lf 57728185999369) (lf 131952334995502) (lf 57728185999369) (lf 57728185999369)) (node (lf 105565935583414) (lf 7600833269868454576168) (lf 105565935583414) (lf 105565935583414)) (node (lf 7047258181) (lf 15973736558) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731940491) (lf 3408193) (lf 130857453863016) (lf 9731940491)) (node (lf 97318390292621) (lf 837753103238774808) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 7822320301741961707564) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 1004403883919212594) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408787) (lf 3506557) (lf 1062942977796046890) (lf 14295408787)) (node (lf 8855301943827363070096) (lf 927847086018904128) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178595473) (lf 7822284280641524072506) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107241) (lf 127552476479496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1288063580368977934) (lf 900809545872900120) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953526441) (lf 9298023787849274884120) (lf 12953526441) (lf 12953526441)) (node (lf 15101272217) (lf 1004392886252634124) (lf 15101272217) (lf 15101272217)) (node (lf 16443580601) (lf 8781415867995595816972) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 127554758180906) (lf 11208417415)) (node (lf 128104984289417) (lf 864793393975787578) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115691389105) (lf 8855256902879259574312) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547813) (lf 1062972118612672548) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794823) (lf 3490133) (lf 8560054952304818077732) (lf 43432789794823)) (node (lf 26941189349391) (lf 1008893187614048286) (lf 26941189349391) (lf 26941189349391)) (node (lf 15772278987) (lf 954863182198259758) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 116011630624828) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268893331) (lf 107212585435160) (lf 8707691961886615994416) (lf 10268893331)) (node (lf 12013838485) (lf 1135023663994601556) (lf 12013838485) (lf 12013838485)) (node (lf 1744981) (lf 9298167921729048674362) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 8707610875103090622472) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1466531) (lf 900827138461597726) (lf 1466531) (lf 1466531)) (node (lf 94905178124558541550665754) (lf 6715389548831227346974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728715) (lf 1062972117002059788) (lf 1728715) (lf 1728715)) (node (lf 16980599027) (lf 8707718963693170966540) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1138821) (lf 210014909153390) (lf 8781442890692871716878) (lf 1138821)) (node (lf 100616656707719) (lf 819749694678155308) (lf 100616656707719) (lf 100616656707719)) (node (lf 1423205656064114732) (lf 7822239229252087496734) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 140752589668568) (lf 140752454795278) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 92919001325701) (lf 3375405) (lf 104465953177656) (lf 92919001325701)) (node (lf 1053936882281627786) (lf 954873077803057187) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295834821) (lf 837764092583591980) (lf 14295834821) (lf 14295834821)) (node (lf 62129453998121) (lf 1004399485335765034) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114910844559503) (lf 3178857) (lf 8707718976887310499876) (lf 114910844559503)) (node (lf 35737416622125) (lf 954857688666898476) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920481182758551622) (lf 1135020364117164078) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449960495) (lf 1062972120760156228) (lf 7449960495) (lf 7449960495))) (node (node (lf 972861642219094152) (lf 105564056191040) (lf 1044949469739221052) (lf 972861642219094152)) (node (lf 93696104730989123407757334) (lf 6862963498122637312024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 8855392031758801862734) (lf 1777875) (lf 1777875)) (node (lf 1675407238955302996) (lf 90169349013516) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 765693304540315668) (lf 4630585349)) (node (lf 31338833174537) (lf 1008913530458210348) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638576082975) (lf 8855337962174994251806) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892547) (lf 1728572) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3211577) (lf 127556100358206) (lf 10403029131)) (node (lf 59926672416805) (lf 1135023667417153620) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 7379535393577343860780) (lf 1646665) (lf 1646665)) (node (lf 16175145129) (lf 950367285326413872) (lf 16175145129) (lf 16175145129))) (node (node (lf 12013723795) (lf 3178869) (lf 792726996932493354) (lf 12013723795)) (node (lf 106114751766673) (lf 954863186225037366) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434569) (lf 9298023804341949300790) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 140753327874156) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627467) (lf 131954482741360) (lf 12550627467) (lf 12550627467)) (node (lf 1405158271937331240) (lf 7822239225953552613400) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6510288981) (lf 122604673794056) (lf 6510288981) (lf 6510288981)) (node (lf 7986798647) (lf 8560027917512914272268) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1105927) (lf 3293455) (lf 11140562982) (lf 1105927)) (node (lf 128104447402149) (lf 837769590745808950) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015844192414) (lf 9297933724652820332584) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315693605) (lf 1004393987374891044) (lf 7315693605) (lf 7315693605))) (node (node (lf 11610988683) (lf 3547567) (lf 17181868148) (lf 11610988683)) (node (lf 130303739125901) (lf 954846693550620696) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 8265069181109560524844) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 1062965522482430002) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876933) (lf 3408255) (lf 7231979454286396899370) (lf 10268876933)) (node (lf 11289920813158002606098) (lf 1135012668878323776) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16175079633) (lf 7600959380553625829434) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363561) (lf 6125057697579801018376) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 999886538786652302) (lf 1008913529116033048) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1515689) (lf 8855392002071987912728) (lf 1515689) (lf 1515689)) (node (lf 761931) (lf 1004399483322499084) (lf 761931) (lf 761931)) (node (lf 1153056760913527000) (lf 8707655913298387664908) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 22541666164743) (lf 3227941) (lf 17181261866) (lf 22541666164743)) (node (lf 8560118005452542083208) (lf 900822184887869498) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115624272048) (lf 7822257249148155150376) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047274535) (lf 1004396186532397094) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 3359067) (lf 6789194542823244169252) (lf 113809185431691)) (node (lf 61026184060967) (lf 92368640786472) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906463941) (lf 864793387331960878) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091565) (lf 127558314950716) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546515) (lf 107212988088350) (lf 1044931877553012784) (lf 10671546515)) (node (lf 16443187365) (lf 6198817661073102192664) (lf 16443187365) (lf 16443187365)) (node (lf 102762974726248130400632852) (lf 8265042170506912530496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 1153014972222357512) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88255274378863047984037892) (lf 1080953531370700830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138001528610995) (lf 7600833264370896437278) (lf 138001528610995) (lf 138001528610995)) (node (lf 1663131) (lf 140751649472524) (lf 1663131) (lf 1663131)) (node (lf 16846250171) (lf 1153051256375050252) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204359) (lf 1720442135784570942) (lf 1098956382189092878) (lf 1204359)) (node (lf 1035927981128999074) (lf 878304193461829676) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356244527) (lf 7084387480700872769566) (lf 35738356244527) (lf 35738356244527)) (node (lf 876645) (lf 1062965520469164052) (lf 876645) (lf 876645))) (node (node (lf 110512261243017) (lf 3178801) (lf 130854232637496) (lf 110512261243017)) (node (lf 26941055131685) (lf 1008916278633300040) (lf 26941055131685) (lf 26941055131685)) (node (lf 15369674949) (lf 1008900880973807660) (lf 15369674949) (lf 15369674949)) (node (lf 13282128667113555558440) (lf 1004417077522071594) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114910844559497) (lf 3178861) (lf 765703200144965670) (lf 114910844559497)) (node (lf 62126769446959) (lf 100065222246446) (lf 62126769446959) (lf 62126769446959)) (node (lf 12322920480632667160590) (lf 1135030259721961518) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192090831) (lf 1071972723750453328) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972878684850651272) (lf 109964250185800) (lf 140753461166140) (lf 972878684850651272)) (node (lf 135802505322675) (lf 7822194189957278826520) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777815) (lf 9298240000213807661152) (lf 1777815) (lf 1777815)) (node (lf 16980549861) (lf 101164465455116) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 97867541135396) (lf 4630683653)) (node (lf 26940786647049) (lf 107214866432046) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228309039) (lf 9298113863140357341214) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 14161576004) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3506491) (lf 17181425726) (lf 11476787339)) (node (lf 33538124849165) (lf 1080987068958376032) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259970569) (lf 8855274919476792344620) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1062965522348212272) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074131) (lf 3309941) (lf 8707655929791062081578) (lf 46730922074131)) (node (lf 132504104607913) (lf 864793392700719162) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027448521) (lf 8265069186607118663734) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695729) (lf 630578718649188360) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1261716) (lf 878288798956634136) (lf 1261716) (lf 1261716)) (node (lf 12416639145) (lf 7084387477402337886232) (lf 12416639145) (lf 12416639145)) (node (lf 6510288921) (lf 1062972116733624328) (lf 6510288921) (lf 6510288921)) (node (lf 16577880247) (lf 747674507984289804) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4765048839) (lf 3375385) (lf 17181229094) (lf 4765048839)) (node (lf 128104447402121) (lf 900819991971561526) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356228145) (lf 1008898681950552104) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906709733) (lf 1004400584444756004) (lf 15906709733) (lf 15906709733))) (node (node (lf 11611021453) (lf 3293509) (lf 8560036937906308562980) (lf 11611021453)) (node (lf 130303739076749) (lf 756691608480841758) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 8855392013067104190508) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016824881924623630630956) (lf 1004407182856798264) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1745045) (lf 3539327) (lf 1153025969620500522) (lf 1745045)) (node (lf 12282388627) (lf 1080973871396290632) (lf 12282388627) (lf 12282388627)) (node (lf 132505178546321) (lf 9298059835337991585850) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347177) (lf 738665109706276872) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140077751713934) (lf 878296495940796446) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526425) (lf 756691601904173086) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 116007872462860) (lf 679963) (lf 679963)) (node (lf 1153056760108089528) (lf 7674674273965792755724) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 9740061028098481635332) (lf 3162407) (lf 104465416306736) (lf 9740061028098481635332)) (node (lf 32438747504683) (lf 1008908582051905594) (lf 32438747504683) (lf 32438747504683)) (node (lf 140750441873584) (lf 7379562412976084877352) (lf 140750441873584) (lf 140750441873584)) (node (lf 16577798375) (lf 1004403883113906214) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955787) (lf 3375457) (lf 8707655926492527198244) (lf 113810124955787)) (node (lf 34637770743847) (lf 900812294115098664) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027366541) (lf 1008908577555300398) (lf 14027366541) (lf 14027366541)) (node (lf 15906676909) (lf 130856849883196) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159239) (lf 107213927612460) (lf 8707718983484380266544) (lf 12282159239)) (node (lf 134152768077988) (lf 7379409281792660979736) (lf 134152768077988) (lf 134152768077988)) (node (lf 972894631594852500) (lf 9298086860234290741312) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7852679219) (lf 1153018270757289992) (lf 7852679219) (lf 7852679219))) (node (node (lf 11342749829) (lf 774711497837576227) (lf 11342749829) (lf 11342749829)) (node (lf 138001260109995) (lf 9297933719155262193694) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389402717) (lf 1004393985898496014) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 93468018163726) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1335435) (lf 141304224686273) (lf 9932603412) (lf 1335435)) (node (lf 1384489) (lf 878307491996762156) (lf 1384489) (lf 1384489)) (node (lf 35738356211743) (lf 8855274911780210950174) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 14966636582) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399558) (lf 3162419) (lf 13959299132) (lf 7379454317793767399558)) (node (lf 33538124898341) (lf 1135017070347386952) (lf 33538124898341) (lf 33538124898341)) (node (lf 6912860231) (lf 7084369473998944649260) (lf 6912860231) (lf 6912860231)) (node (lf 132506789404841) (lf 140752455024682) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 936845489248256140) (lf 3342701) (lf 828753594928267302) (lf 936845489248256140)) (node (lf 62126769446953) (lf 113259361976366) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405532684431) (lf 7822257256844736544822) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080995317913796814) (lf 1062977070374420584) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3959676955) (lf 116559172468820) (lf 1153049060707205182) (lf 3959676955)) (node (lf 9076626847213796245654) (lf 837753097467314200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 14966390792) (lf 1827015) (lf 1827015)) (node (lf 2007253) (lf 129751768203276) (lf 2007253) (lf 2007253)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 114360215797796) (lf 11074084997)) (node (lf 57727112224777) (lf 113262784528430) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691405471) (lf 6715389554328785485864) (lf 106115691405471) (lf 106115691405471)) (node (lf 8929278100447367282850) (lf 15571083368) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3277117) (lf 127557308317776) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 756688309945958424) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 99135754527527676485877768) (lf 7822284272944942678060) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 1098994319367241776) (lf 16846266603) (lf 16846266603))) (node (node (lf 1243039678253408260) (lf 3219847) (lf 8707691958588081111082) (lf 1243039678253408260)) (node (lf 1080969475564863656) (lf 1008908580776837178) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132505178595529) (lf 8855446061760190873654) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992432) (lf 101164197019656) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1302559) (lf 878301993096364056) (lf 1302559) (lf 1302559)) (node (lf 12953526455) (lf 8264979098121896673304) (lf 12953526455) (lf 12953526455)) (node (lf 1777877) (lf 1004384090159480844) (lf 1777877) (lf 1777877)) (node (lf 16577798329) (lf 7010528436916257636364) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 11408998442) (lf 13355786375)) (node (lf 101716168319113) (lf 954870335600754742) (lf 101716168319113) (lf 101716168319113)) (node (lf 1441187619047702584) (lf 7379517376979811090472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1004407181514620964) (lf 16443613413) (lf 16443613413))) (node (node (lf 1417357) (lf 3457359) (lf 6789167521225479897124) (lf 1417357)) (node (lf 1062944631225090188) (lf 837756401773658142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181295691) (lf 9298239971626505338924) (lf 7181295691) (lf 7181295691)) (node (lf 16175177963) (lf 1071979319209607224) (lf 16175177963) (lf 16175177963))) (node (node (lf 1677910023) (lf 107214866432035) (lf 1153049059365027882) (lf 1677910023)) (node (lf 8929061901273685835922) (lf 1080977169931173966) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 8265096210403906191418) (lf 1745107) (lf 1745107)) (node (lf 141303419347121) (lf 6494001586253917896712) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 417827) (lf 878304192522305566) (lf 417827) (lf 417827)) (node (lf 34638710399019) (lf 7379454321087469649950) (lf 34638710399019) (lf 34638710399019)) (node (lf 12765696388744587329562) (lf 1004410478438940684) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 8389615675) (lf 1044912086343712780) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 92918464454791) (lf 3309863) (lf 129754184122416) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 1135009371618508858) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 614467) (lf 8265042157312772997160) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1004417077253636134) (lf 16040911047) (lf 16040911047))) (node (node (lf 927820697673220230) (lf 3490145) (lf 8707691955289546227748) (lf 927820697673220230)) (node (lf 61027123585067) (lf 1080956279210246184) (lf 61027123585067) (lf 61027123585067)) (node (lf 114362766885004) (lf 927847081589604398) (lf 114362766885004) (lf 114362766885004)) (node (lf 7584211051) (lf 17181696060) (lf 7584211051) (lf 7584211051))) (node (node (lf 10330428896601853558792) (lf 13087408174) (lf 1153049060304551992) (lf 10330428896601853558792)) (node (lf 1499191) (lf 6715371531134182948888) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 9298167925027583557696) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 936823494652952584) (lf 16846315699) (lf 16846315699))) (node (node (lf 8412490009117514285188) (lf 107213658374184) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1126004372998013082) (lf 900806791724908574) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826975) (lf 1004403881503293454) (lf 1826975) (lf 1826975)) (node (lf 139105067245805) (lf 130851414065166) (lf 139105067245805) (lf 139105067245805)))))) (node (node (node (node (node (lf 155659) (lf 139105000128748) (lf 8781415869095107444750) (lf 155659)) (node (lf 88859811084653856798556166) (lf 927848736896958504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723839311917) (lf 6863008537417445982238) (lf 68723839311917) (lf 68723839311917)) (node (lf 193520556802128) (lf 1044957718626762766) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 84122371432581) (lf 3260715) (lf 104465550524466) (lf 84122371432581)) (node (lf 129205167022219) (lf 1008913531800387648) (lf 129205167022219) (lf 129205167022219)) (node (lf 11953940559313576148996) (lf 9298167911833444024360) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 1098994318696153126) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 3228003) (lf 1062939679261163556) (lf 97316511015053)) (node (lf 91277957943850287122169870) (lf 864785696119324716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 1080973869248479278) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 1071979319612260414) (lf 7584210991) (lf 7584210991))) (node (node (lf 84122774184073) (lf 102264245608506) (lf 1044942872669356092) (lf 84122774184073)) (node (lf 93694038668630720082395158) (lf 9297915701458217795608) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 581655) (lf 9298113886230101524552) (lf 581655) (lf 581655)) (node (lf 1675407238955417700) (lf 1153025967338799112) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 872488965) (lf 1157563658807279808) (lf 17181081620) (lf 872488965)) (node (lf 31339370061863) (lf 1008900880973791267) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576148527) (lf 7600959365160463040542) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876131) (lf 14966734898) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3506487) (lf 2097212) (lf 2885804043)) (node (lf 59926403964941) (lf 1008922877850550356) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893165191) (lf 8855256905078282829868) (lf 13893165191) (lf 13893165191)) (node (lf 15638241481) (lf 116010288382000) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 3457393) (lf 1153025969352065062) (lf 10134659219)) (node (lf 106114751766697) (lf 837769595913191478) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092016033906830) (lf 7822284278442500816950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1099008065611399276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579275) (lf 123158389719136) (lf 10671579275) (lf 10671579275)) (node (lf 31339772715033) (lf 6863008534118911098904) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 1004400582565707784) (lf 2023575) (lf 2023575)) (node (lf 7986896951) (lf 738667308729532428) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 96768163708966) (lf 11074183301)) (node (lf 97318121824421) (lf 131954482479150) (lf 97318121824421) (lf 97318121824421)) (node (lf 864796144299327646) (lf 7822194198753371848744) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258149) (lf 16376389748) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731940491) (lf 3440961) (lf 17181769832) (lf 9731940491)) (node (lf 130304007577771) (lf 864774701003046936) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 8855337969871575646252) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 116010422599730) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876933) (lf 3539325) (lf 1071950177185005610) (lf 10268876933)) (node (lf 1466419) (lf 954868683783176256) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 8265006138411358617658) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363565) (lf 129751499767816) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10551816850382935736334) (lf 900827138058944536) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953526425) (lf 7822320290746845429784) (lf 12953526425) (lf 12953526425)) (node (lf 1777865) (lf 1004393985764278284) (lf 1777865) (lf 1777865)) (node (lf 16443449529) (lf 1153014972490792972) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 129753781469226) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 878307492936286266) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197744825) (lf 9297978760649094119464) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 1071979317867429924) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3359063) (lf 8707628904894762926116) (lf 43433863667727)) (node (lf 61026184060971) (lf 1080950781652107294) (lf 61026184060971) (lf 61026184060971)) (node (lf 13893197963) (lf 1008906378532012078) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091621) (lf 122608700391484) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671562903) (lf 86871082557470) (lf 1153022671488221232) (lf 10671562903)) (node (lf 16443138213) (lf 1080987065535823968) (lf 16443138213) (lf 16443138213)) (node (lf 64327135043605) (lf 9298239979323086733370) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419117745) (lf 1153012773199069192) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1351717) (lf 927848736225869854) (lf 1351717) (lf 1351717)) (node (lf 94905178124558541550600218) (lf 6862963501421172195358) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056403) (lf 1071979316256817164) (lf 2056403) (lf 2056403)) (node (lf 16980599019) (lf 1153025967607234572) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204357) (lf 210014909153342) (lf 9002803819577788989454) (lf 1204357)) (node (lf 127005875314855) (lf 837764092583575587) (lf 127005875314855) (lf 127005875314855)) (node (lf 1423205656265465900) (lf 8264961087021922041886) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 140752589668560) (lf 1004399483859370004) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 92919001391241) (lf 3391789) (lf 114361557975096) (lf 92919001391241)) (node (lf 8633913990596238000266) (lf 954873083104755784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15369576645) (lf 864785690750468140) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960349040712) (lf 1004403883382341674) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 97316510998665) (lf 3211625) (lf 8781505953182282924068) (lf 97316510998665)) (node (lf 62125695688749) (lf 1008900884195442732) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322785372643846045710) (lf 1080980466318344238) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7449927759) (lf 1044957723055947856) (lf 7449927759) (lf 7449927759))) (node (node (lf 972878684850667668) (lf 105562780491840) (lf 1062963868517138492) (lf 972878684850667668)) (node (lf 93696104730988573316399126) (lf 7084324427007554584600) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827033) (lf 8855446074954330406990) (lf 1827033) (lf 1827033)) (node (lf 16980549875) (lf 91268860657676) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 91270471270436) (lf 2483134469)) (node (lf 57728185999399) (lf 1080958479508570156) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228341807) (lf 9298059819944828796958) (lf 4228341807) (lf 4228341807)) (node (lf 1892515) (lf 1826876) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3277113) (lf 129755123646526) (lf 11476770955)) (node (lf 33538393350157) (lf 1080987063388209187) (lf 33538393350157) (lf 33538393350157)) (node (lf 40136939708425) (lf 7600896322462261133356) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789159081) (lf 1004410480854859824) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013756563) (lf 3195253) (lf 7010555475006696325162) (lf 12013756563)) (node (lf 132504104607917) (lf 1008906381753581622) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 7822320307239519846454) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 140753462091886) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094669) (lf 138549405024380) (lf 10403094669) (lf 10403094669)) (node (lf 1405154423445192728) (lf 8264961083723387158552) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 5973385289) (lf 1004407179635572744) (lf 5973385289) (lf 5973385289)) (node (lf 2023667) (lf 8707601870102859120652) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 104464745218086) (lf 1006706695)) (node (lf 101716705222823) (lf 878304194132918326) (lf 101716705222823) (lf 101716705222823)) (node (lf 1581121) (lf 819747494782418984) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1004396186398179364) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731940485) (lf 3178821) (lf 6272640672762163413028) (lf 9731940485)) (node (lf 97318390243469) (lf 1008889889079164952) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769540) (lf 8855364991469339918380) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 1071979318806954034) (lf 1941613) (lf 1941613))) (node (node (lf 14295441557) (lf 3441023) (lf 8560145027595900534826) (lf 14295441557)) (node (lf 11289920815357025861650) (lf 927851484065415240) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101206673) (lf 7822320309438543102010) (lf 15101206673) (lf 15101206673)) (node (lf 132507192074417) (lf 6272631650169745866760) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 999903581552459926) (lf 1080971123154092056) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1515673) (lf 9298113859841822457880) (lf 1515673) (lf 1515673)) (node (lf 1007709) (lf 1004400582834143244) (lf 1007709) (lf 1007709)) (node (lf 1153056760913526968) (lf 1153018271025725452) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 40133852209159) (lf 3260709) (lf 97868346441776) (lf 40133852209159)) (node (lf 8560118009301034123400) (lf 900827140340645946) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1153027620231119024) (lf 8264979106917989695528) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927719) (lf 950356289538883622) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 3391835) (lf 792723698397610020) (lf 87420906365063)) (node (lf 34637904994319) (lf 819747500822282280) (lf 34637904994319) (lf 34637904994319)) (node (lf 13624713357) (lf 900822184887795758) (lf 13624713357) (lf 13624713357)) (node (lf 16175177901) (lf 129756532932668) (lf 16175177901) (lf 16175177901))) (node (node (lf 12282159251) (lf 92369916657704) (lf 1062946276330930224) (lf 12282159251)) (node (lf 16443187349) (lf 6346391613663047041048) (lf 16443187349) (lf 16443187349)) (node (lf 119311307415701) (lf 8855337980866691924032) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464106941382832) (lf 6789194527430081380360) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10773348921001831055364) (lf 1080971123556745246) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105015911211163) (lf 7822194193255813709854) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 140752454778892) (lf 2056347) (lf 2056347)) (node (lf 1135045111048913082) (lf 6272559595874242691086) (lf 1135045111048913082) (lf 1135045111048913082))))) (node (node (node (node (lf 1335431) (lf 17249050865) (lf 8781505941087655018510) (lf 1335431)) (node (lf 1035920284480454790) (lf 864785690750451747) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356244511) (lf 7379535385880762466334) (lf 35738356244511) (lf 35738356244511)) (node (lf 876647) (lf 1062972117538930708) (lf 876647) (lf 876647))) (node (node (lf 6198790635083801870468) (lf 3211569) (lf 17181376568) (lf 6198790635083801870468)) (node (lf 33538393350187) (lf 1008916280780783688) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412670170696942895236) (lf 1080958476085477420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960348811304) (lf 1044957720505810986) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 792713258540826760) (lf 3195245) (lf 7010555472807673069606) (lf 792713258540826760)) (node (lf 35737416605737) (lf 102264245534766) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858267791) (lf 1135039055815114798) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 1071979320820219984) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269787) (lf 113259361976387) (lf 7674728344649111994430) (lf 1269787)) (node (lf 7010591510958326464662) (lf 8264916047727113371672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728711) (lf 1004379691844468744) (lf 1728711) (lf 1728711)) (node (lf 16980549845) (lf 9395732492) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 101166076067876) (lf 4630814725)) (node (lf 57727649128485) (lf 109955994992675) (lf 57727649128485) (lf 57727649128485)) (node (lf 4228309023) (lf 8855446048566051340318) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 14161674320) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3178813) (lf 114362363281476) (lf 11476885643)) (node (lf 59927477723173) (lf 1135030264486920288) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874249) (lf 9297996777246626889772) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 1062972119417978928) (lf 7315742763) (lf 7315742763))) (node (node (lf 46730922074117) (lf 3252619) (lf 8781442906086034505770) (lf 46730922074117)) (node (lf 132503030800529) (lf 900822189719748666) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101206735) (lf 8265096208204882935862) (lf 15101206735) (lf 15101206735)) (node (lf 62129722499121) (lf 81372987424776) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1261708) (lf 878296495538143256) (lf 1261708) (lf 1261708)) (node (lf 12416639129) (lf 7379535382582227583000) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 1071979315988381704) (lf 5973286937) (lf 5973286937)) (node (lf 16577781943) (lf 6494019602851450667020) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 96768432144426) (lf 9597689991)) (node (lf 101716705222821) (lf 900819985864613942) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738222010417) (lf 1134999473395974184) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443580645) (lf 1004403882979688484) (lf 16443580645) (lf 16443580645))) (node (node (lf 11610988677) (lf 3342661) (lf 8707610890496253411364) (lf 11610988677)) (node (lf 792728653582860428) (lf 774706006990356510) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560262142083443769480) (lf 9298113870836938735660) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429734148749317144620) (lf 1044957721445335096) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14295408773) (lf 10939924547) (lf 1153029268155433002) (lf 14295408773)) (node (lf 16308953267) (lf 1135017066924834888) (lf 16308953267) (lf 16308953267)) (node (lf 8855446076609906933904) (lf 8265069188806141919290) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856721) (lf 8560027915313891016712) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 303139) (lf 107212987285534) (lf 303139) (lf 303139)) (node (lf 12416524441) (lf 6715371534432717832222) (lf 12416524441) (lf 12416524441)) (node (lf 1007691) (lf 122604942229516) (lf 1007691) (lf 1007691)) (node (lf 1153055660596461752) (lf 855760899175579660) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 9740205152082650513412) (lf 3211559) (lf 107763951239216) (lf 9740205152082650513412)) (node (lf 90067113590792198824411146) (lf 1008913531397734458) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1597507) (lf 8265006128515753967656) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 116009617293350) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955783) (lf 3408225) (lf 8781442902787499622436) (lf 113810124955783)) (node (lf 25841409253391) (lf 927833891879370792) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906513037) (lf 1080966172666970158) (lf 15906513037) (lf 15906513037)) (node (lf 16980484269) (lf 134154579509308) (lf 16980484269) (lf 16980484269))) (node (node (lf 6715326495144419672198) (lf 9664053283) (lf 1153025970023153712) (lf 6715326495144419672198)) (node (lf 134152768077972) (lf 8855148807692109463576) (lf 134152768077972) (lf 134152768077972)) (node (lf 1098997070630109332) (lf 8855392024062220468288) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846332147) (lf 828737102253850632) (lf 16846332147) (lf 16846332147))) (node (node (lf 15369314469) (lf 774711505823563816) (lf 15369314469) (lf 15369314469)) (node (lf 855786745484361882) (lf 819741997224280094) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369941) (lf 1004396184921784334) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 96766553096206) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1597579) (lf 17248952545) (lf 104463537258516) (lf 1597579)) (node (lf 26940786663461) (lf 927836092177694764) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592311) (lf 9297996769550045495326) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 14161362986) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399556) (lf 3227955) (lf 15570108476) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 954876383787122766) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893181639) (lf 7379517379178834346028) (lf 13893181639) (lf 13893181639)) (node (lf 15638257865) (lf 950357389721616432) (lf 15638257865) (lf 15638257865))) (node (node (lf 936845489248256136) (lf 3211631) (lf 8707691956389057855526) (lf 936845489248256136)) (node (lf 11215908654132681343016) (lf 116557896908846) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8781650092566125297862) (lf 8264979114614571089974) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957436268750) (lf 1071984269629177960) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1302683) (lf 116557896908867) (lf 1153052359242137662) (lf 1302683)) (node (lf 9076653869361651826838) (lf 864774695634190360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 1004392885984198664) (lf 2023647) (lf 2023647)) (node (lf 16980549861) (lf 17181016076) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 127554355527716) (lf 13221568645)) (node (lf 31339370061833) (lf 116561319460910) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691372703) (lf 6862963506918730334248) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 15839420524) (lf 1876069) (lf 1876069))) (node (node (lf 1206988890263601156) (lf 3309885) (lf 129756331606096) (lf 1206988890263601156)) (node (lf 90673421184014633310388236) (lf 774702708455473176) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 99135754527527676485861384) (lf 8265006130714777223212) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 1099000916437008432) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268876947) (lf 3375485) (lf 855777391849996330) (lf 10268876947)) (node (lf 1080961228892078224) (lf 1080966174814896186) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858284177) (lf 9298167919530025418806) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488510795824) (lf 9127297032) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1288046537603203086) (lf 837759151089598488) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 101717107875993) (lf 8855274908481676066840) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368537) (lf 14161117196) (lf 14564368537) (lf 14564368537)) (node (lf 17248985321) (lf 7674611223571009454092) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 104465013653546) (lf 10134610055)) (node (lf 128105521160357) (lf 1008906383028650038) (lf 128105521160357) (lf 128105521160357)) (node (lf 1441187619047702576) (lf 7600878305864728363048) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 1004417077119418404) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3211601) (lf 765702100633337892) (lf 1171471)) (node (lf 1062946280693858444) (lf 864777999537930270) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695947) (lf 837769590141796398) (lf 1695947) (lf 1695947)) (node (lf 132507057873069) (lf 1099000916973879352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3691192343) (lf 83572547674136) (lf 1153051258388316202) (lf 3691192343)) (node (lf 12416606373) (lf 1135020365459718222) (lf 12416606373) (lf 12416606373)) (node (lf 1728707) (lf 8855392020763685584954) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 6789149491433807593480) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1351843) (lf 864780749256523806) (lf 1351843) (lf 1351843)) (node (lf 33539064487979) (lf 8855193846986918133790) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827019) (lf 1004417075508805644) (lf 1827019) (lf 1827019)) (node (lf 1007731) (lf 1062926485121630220) (lf 1007731) (lf 1007731)))) (node (node (node (lf 110510650499207) (lf 3326247) (lf 130853695766576) (lf 110510650499207)) (node (lf 90068884532267569981440010) (lf 1135009369000796218) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1614019) (lf 8855337967672552390696) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1044957720237375526) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764490) (lf 3514795) (lf 1153022670682914852) (lf 927828394321764490)) (node (lf 61026049810447) (lf 1134999474738790440) (lf 61026049810447) (lf 61026049810447)) (node (lf 129756332376204) (lf 1080969471201902638) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129856929871) (lf 1004410481794383934) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10330573011789929414664) (lf 100065222246435) (lf 1062953972912341052) (lf 10330573011789929414664)) (node (lf 34638441930803) (lf 6862945483724127797272) (lf 34638441930803) (lf 34638441930803)) (node (lf 974937) (lf 9298239982621621616704) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 1044909887320457224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368103) (lf 819747502097350696) (lf 1368103) (lf 1368103)) (node (lf 1126002723126591642) (lf 927828389891784734) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 116008006680590) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 17181032462) (lf 141304224719085) (lf 141304224719085)))))))
set_option maxRecDepth 524288 in
private def p33496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bb696981808f8f47c45e9879d188e1f0c3e387990772313461e92e1256a3122454c8cd11514bae8d6845d25d323f4973c8ff1191482e1e491f117a61e7462392ad189217cc2d685590f0227dc3cc879b189a4b848d68c3d11ee10ec3d9835312860fdc1cc88e3241615b40fe813306e54b962e386ab0fa94a8695088e2a5c705940b48022a55b17e42e192aca5c31f6c8d692cb25bf23d496ec94b12914b663f492d58dd6201295cc35307720e6a947c7ab083e203a8f8c1a90bfa1e746238781257247c4626928f18924aa4969c133036947c63ce8c4725721e0496985fd23e22de48d78173187a4b5462087ab0fb61e7462392d925b710d461d52d9901e42d44a488231296312496bc8f523594b561d2841f216a1f0c84652d38fb606a42ac8411088230f43d5880f1292252c0da88e1026605242b685b116f14b460a481b4a59f11cc3e1846ca59b052c0da52cb8f5610dc40752c9888205cc8d752c78b6a1812962c80f258725244a588c308b94b0621292a58bea4a1c95289410afe250c47b8604a57f1eac20f92a4a57b051c95dc13f004549fe95c85f90b86182c306928f189a49fc208841f084a30f45e98173235549fe94389411286253493f853718894ae62fb85f3189a312495bc5f9251d4ad62fc860ca567127c26b52b192862502957c417033a0702956c8230c194a662e583d525314aae3cc8c4ca55315642d6856d254f47248d652a58fb64a1c40792a392824a864a1894ca53f15b40c0929d91c6250c42b529ba3860702947c5c3251d4a660b3818ea52f1fdc30291c7a38e250294ac16b031d4a4e1a9839a8f2b1e3c3ca863ca52323fc432528f90321832946c45d25172174944c94b11854a1e3ed87f6a50b0cf418a9080a3e3059c8d741ed8bf247c201bc03703d94a0e2dd8574a50312342ba527f903e20646258c4d0e0a49f63ed8810a4f702bc8f9527980ee21d643a893b107949de02181fc8d031a0c34085a8a4eb1b1c38d47d783c21a0c3eb52738c6a18a402d8216a4e3216c434526f8082008a936c6c1015e0b34147524f870619bc927526b8cfe1c6a934c0b70be1499e2e385a8a4cb1b04145526383ca0e4c33c82530429498635d82dca4971ae417f80a704f5220e33c82532431185602982f703ae185410386130c2e07ac92592568c2b075c43a8877127624f4434888303d6185492b525f81f2497602f85a8a4b721bc20588bd924222f292cc6730e35495e05382f704f549563a884690685494e3d992518b8e1ac43e9524f83ae08841808204a49b02d4146524ba40a21a246ac8f311a9492690b886883e3075c0f8524789e217c2922c4a109ad490e27785f0a48319b434a523f858a02bc144523d858a0a3a917c727245d48ee3f986d4a473128c011523788f2159c244522b85ca029c915523583ca18a4318821b002a0d728d3c6b9234d48ce0f280130036086c315835ca463075c32881eaa45f1ad436a522d814602fa436c86d126e22ec204522b83ae0a5413b47d780ce08623e7c7cf0b261f5a914c6bb0df122060d681ab0045211649e88449057220441588b7081d489e440882b116e1022912c6310e3520a64148008905b20b400452238cc21be2910c66b0e5e1a42245c4790c9e159c245489d89da17c242dc93b113920ee0c188379076216a3c5c5eb09fd04ee3c5813b106e24d290fc89f126e221290dd21b1139246e03185a89067246c41988bd081d48764698933924224ca90dc93b116d48660308216923b084c10a80130c520a4241cc8391239485e49d887490f3245436b4831906221e2485c61d1072242a90ac6bd0d7e17c2909c63d0046084431e80230f6e48460ba839ea41f21dc906c93d1105480612381df241607f430f86212401482e005800d042e18a414652098d820a32903c0a50546102413b9205116d214e23f804b0cce125a41bc83710a5481649d888089b30774117838109b200141a652038b2a1f4a900c21700260a328ffc4e309fd47f68e681b8909323cc42451fb83be012c33381fca3f324648fbc93710d947d636580b9051d241e41889070c3947ce363828ca3e316e430551ef83b6014c17b82068203252c42e40ff81fe004c08051ed80a219b410351eb82a206ea8f4c1e5239a008c09581b2a3cf07e40a8837aa3cb02e42f851e3878a11d28f0c0b50d820a428efc67f0d761c8a8eec33101a204722a9c5f90b82154c30551db81de13227abc22b043e3d5a8ecc5f90b86207c3064eaf8bf214dc26f85208993067c0e644c1899213042d44ead9d5e3ab42d44dd99bb2376c2d451d787d60d743188290a3ab1b2414651d387fe47463f687eb0c791b160d3802289b319b410444d389b2164426946c38d8a1b0c2f851cf8b9206428e6c1a10346008a8e5c5c90325472647b86999286238a34bc6990c261a5a8e3c94311ed47160ef81e104d9470e2c4880ea38317ec24f84df0a6a14828dfc7e9100d46f626f84fa8e431b1c148471f8e4218a438f51bb90ba252c42a51b98786172c0c951b7901e237e43288ff12a50656144828d034a1b2436585f0831706542ca818a87f3234449e88de87ef0fe42f783f6a36b19ac35c8712a3671b84378863ca3631b8c379863ca35f06a40e751ad8b5a17cc30251ab833e073a8d4c163038102c605680b10be1469e0ed82fd07ba09e28d2c1d703d9) (ReplayFast.packedGroup 6 0x1ef60d2851d81a606da255c3e317a631042128865187a072c0a492f287c717f42558173099246ac9a18411187e30ec3f183e30b7a311c8d688f5129625244088711266e31121f1c5fd095605cc9a18c3f0fc646ac61d841109921ecc620857903961f1c4fb87d30a3a205c34d8c4d243217d4201839d26360d1c47a88fd129623fc458894911924d241f1451d98763104625833d0e0e0c54711907f0b52147438f44ab833e31042bc81cb187a107c9618c4d102e4aec5bc83a50f7a42343f184ab187d4aee2fe8167257611148d545798af24ab462481cb0f8e4d045e9933f187a1ecc3e885ab0b7a311c2f992fb08e210ec61f533fa6822f4c2bc92ad267e31229a0caeb0af24ab4624935d16f216d40cf92ff187a1eac2fe81cb0f8e4d843e885950b7a171c8d784c92356311c6218c3f01e610442f987e3188a203c2959340a6c315e40cf85fd0396169c2648475020e06da9aec1cb0b96059c9ab535b8d364d3c3f288028af315e4624860d8bf218322bcc57918814a162a285248af31f1c0e587cf13ee425c9ad8b79074a30f43d987d10b7a311c8d688f511fa252c47f885d129223249ae8c4d0af22f4c0ad92af187e0d4c942837706ea1a949afc15103f915e63ed87c70396425c9ad8b79074a30f43d987d10b2a392c3e789f70af213249a18411187e204461d928508061a6c22f921905da41529aec7c70396425c3e790a71012115c840875925094d6e0e587c726b3172c3e885a726af05240c753558f661f429a9c7db25954d3e352934f0c794d462c3817ea5b71eac96d534f8db61f9c40051af8bfa46ba9a6c7db263f4c7c8d4534b8b3e169c8d7c43d235d4c3e46188c9129623fc42e88fd261e070295dcc4b0396172c0b3818f032600ec2fe8c4113ee27e40d481cd18760cf402b83150e0e41fc38f80f525754d2640882e708bd4d1e963815b12020704433c8cd10cd4d162a7860aa68711048d752dba5b6203a9a0d2df0c014cfe21b886483970f240e5533d8bde200a99dc38b114b24e4452533983024cd647c933392722162944c7b10f5e18f2432c7c725124b2c4a48953129623fc47a8865263617448d4531f91be4b2a973c14500454b0e3e387db0bea4a3c96f931aa51b4a340e04fffa5ce11724a0c94312821fe24fac7e91005072e62081cb17a627d43e58fff1892432e2fc90ca9fff0e841e78b7925863ffa977c8c31192252c47f885d11fa07042e88604a587109494492cb0f7a254c0cb88ff10ca46a2944c7c70bb6173c8d492a1263527d672583b913ea3124306c5c30c1927d61e78b791882072c5e98425216a0e843e38c3d088e06943de87d90fb64c7a0e5cc410bfa27d40e58c492197182c2a78aea93eb067c2fe83a10b2a16ac2e585bd0b8646ac5bc8c47189217cc30288f511fa252c47f88a31292232499990ca9263107c961928e8fbf4a244a441cb83961f242fe8c4107421f1c0cf83cf16f24bbc8d58173187a107c3de89f5216642b43ed87df0fc61174321840d0f0e22ec49b8930a5df067c1d084ab219730fc3f187bd1fff0ee461e44ab8822067c2208c3b187a1ef44fa87db08c2313418a84aa93eb1f1c46188c9129623fc4a488fd251e173c98d44ab902e312a0e5c5fd0396183462441cb833e31041d083cf16f215e40e58c3f0fc61ef461e8173250a1ecc72485fd0f8e1f342d486770d5612aa3dec5b502be4a3c4a4894b25dd15e62fe93352355072e6208e490f8e43340cf89f713ea1104942872503961ef43d890c7042a190c82a866d0d22244c460887303d6410c8fd836b2176409c2bc8567188d072e61d87c713ee1f34355869b042a415425581cb1ffe0bac18190810e9e432a255ce490bfa27e40e685a900c612ac99bc0f315d54cd685a8173083e30f2999c4110882118461e8c3b0f56057c40982ed071949fe0ce860311ea252c0ad842d24fd4a86950885ca66316d40ce91bba3760702997c86525ce117a996c55d0aed4c6e8d68605188e16ac2da855d26354cae069853b09be13f2994d07f20ae0be482353278bea230c47a893f08be181c39b87f8a64b195437c5075a11a115c83a532389b61402990c55d0ae54c7e4018c4ca63b23fc47e52859896113c9428c3aa6372de498cc14b0aed4c5e1dc87d0a62b16c40c051bba3760602989c15b255d027e25185a8813b0274005809ea6230e94230530f8b021812986c7910f3618f2985c31508c14c261a983f6a60f1f7420187f6a60b0d4c1fd52ab8b96063a3e3c7c725554c0e3838810a543252c47a527f90ba07023e3c7810f8e30fc3ce8c4724fe31049568c490fc617dc2d692fb17a6067c97f8c3d0f564c0c21592a1101d4c0e2d685590ada4c0609992f0a5ff17f421f8173039d4bf647192d30ad94bee3f18431033a4be630288f525ef252c97ac85d12924a6a979c5cb25294bc60cf81b4a4ff100c2fb92871282250c47b927f235a31228edc17123b5482e0d380eb03991f1e3e38b7923e3069496847c7a556482c62091f117a61e7462385b10f8e10942ac87810bee1f6c97883a5187a1e6c97992a90ada31244718943129a204461d870723b2312a978c79d188e17dc9058c4123e22f4c0ad87c70f021e6c9788c3d253e4bce099835313ee069493b529f8b62156494f5277837249dc1b952f18fb6056c2d8928f1292252c0d292ef90aa)) (q (ReplayFast.packedGroup 6 0x86487f917d044a44820d8c5550d56171c40b93d5197e16d466185f50c0a23dc4a188e30b8e072c50c8a1d0ab24bf41d38c9d0f661f4c3c0879b0ada15a40998485099e134c251808b239a07f41b98355004603140d852fd8ab216d42fa860511ee250c47a894b0b8e4d145f4819f279232743d993bf25f94d162ac85b50c0a23dc4a188e311ea252c2e3815b268a4f3464e806b0f66134c3e984850f0215a28b3c5c7197e4dfc9ea8a19143a459c66193898b8e1e643e887cf10061ec435393a8a2cf46b447b894311c623d44a585f30ab233042e385b50396459c1d38c9d0f661f443c0856d02f64f645f485fd271205cc8608f4b021613229ecc9490fb62bac64751679982459c0e5537f8b8e4dfc9eaccbd0aef15740aa8576a6ff330465f81cb235a23d44a5894926fe2fa42fe93d5193a05cc96484c9235632ac07984110fc632ec9ebc70510214f561d393c8a6ff32fc8d688f5129628640ad93d5198627e465587e9268a32743cc835326fd4d163d5843726894f563f88826a7a712842d453cb8bfa476c0628105004605b426448a3997e4f2c4518b8ea7a3034c0d948a38b6a330c1dc8c9d02be0e8445181caa77306fc2ec850ea72f127c29f84d6a71314bc9cb9388914717d430288f51296228c9dc45778f3a15da9e6c5b5107646b29b8d3a926e14f2e9e693caa79f137c27f53cd8b7a32f45c781cb279a32e403983a10b6a0ee464e91ad02be20ee41d8900a663056c99853cd8b8e4f2e5c793cb0395482e9058022a7970e841dc9337193a32f48d688f512964f26451815f27731eac9dc53c7902e1e649b788030dce4ea29cacbe90bfa05cc8d58441272a32aa9c1c039012d459e19e938322cd4e563f19394a66f15740aa93368dcf1b9c3cf8808a78b06d40db814302a24f0e0628022a78317ec24f85a8a77f1e043e953bd9166217a905c5fd24154eee26185a8a7734d9c64753b7888205cc1cd53b58bf2151c30548e591ca2512077c0eb01de008a9d9c53709f54cfe1db933ea763056c0e053918a564e429d7c7990fa14eb63ef8460a757230c22f53a98fce1f9431e53a78bde201a9d2c93911b105f699a817c8db71b9c36d53a38b6e060a9d0c07316111b6e36d863ca73f252c4a4880e913f24dc44f53178f661e6498b539d8fc610ac3d5880ea5f34be49cdc5810afe46da9ccc7b307861f52991c5630b511cee39d850d0d9e4c8a9cbc0f319750f8e2df83e28ad715642b55395901e4e4e2178c8ea6eb4dd42315391893612f29bfc80706ea0ddc023937ea6e716f49b9538f87464e3618e8460a717077c1ba53898a6214bc65c91c119754d7e1ba935f06ed4e1e4508835801223cc41a43e38f420f8a8f9c1e323e54e160ad8180a7070c4c6475381886e46a29bfc66103f94df62ac81330ad94dee0738c8e91cb23fc47248db9296236a9bcc7e926ef1e644015209863a2c420c2c1e3241105f60c2858102f94d9e21a9366a6eb060499988c6a6e7157499b52818aba4a02494c9011196118a493c929124d4dc63758800a6df1ec434d87cca6db0c442118460a6d7230c2305369919611829b3c20107194d964a888939252224a945c41702b6117494592aea6c710c48db536182860544011415782ae4b9a0eac5fd02e606a40ea535d89be17c29a6c7e926094d2606c81b88af317d43ed8578a68b21744a481c12687176c4075277a4ee0ddc3328372a6830ecc23843998e0a428a1cbc3970b4e0e628dbd1b703814cfe0a5816b0b7e063a4fcc7e313f14cde3d08576a59317f4964531b8806117298cc0d303754bfe2e292f4a5f704cc46652f582d60edc9ab52db82aa06d2961c1c12516118294bc5f92689432e3ef845e9fff0d4c1db8376989b02448e54c4b81a60482043c08700f6008a624c5f5252d22ce4a188b2988f252c4514c438302310c42a48e79296239c2c54c45a5d21182621c94b10ba25248d48c418bb64b2a61fc55d029616fc2bb48cd834a06d2465c8cd119523f647e84031ffd30f60cf92d09877254446ec92911b92f4e3d0880296f310dc9a64865878e062a3e3c3c708e915e640792df0c09072e0e58c490b86432a0e5c57903962084625881b189a1f6c3e385f5263623d44a5894910ca2f4c61d8aeb88724c0a4fcc431033a4bd24fbc43b08d921963e385790396206c62685f5263623d44a589490fb64b6c61e8761833e4bfa300c5b30a6218022b9c0f3238113062b085f0895719e435943e38aba4c620e5cc410bfe15e41f18bd3084a12ac5bc815b039616342c785910b7a311c8d688f5129621744a492af0382071461f81970bb6037c40886fb0982209c61d871115d64a1462244c18f8e1fa42f881b709e2201a0e5c3e317a612ac5bc815b0af231042128865187a1ecc2ff81cb0f8e1f4c2608c4d104e17d43b08763263623d44a5885d038a037c57580d3023913062558b790b6a0f8c5e98579188210944328c3d13ee27e440b8c4b258613042cd816f02ea15cc61f81a50fd206d40db8041016302c401145738f8e1f8c0ce92f525f2252c2f988f5188e18242b98531091a310a260cc4107c62f4c21284ab2586130457552c38af2205c62585fb188a1c1495dc71f1c8913062bc88171896219461e87b303961f1c3e98b790b6a1ef461f87e3033a4bd497c894b0be623d462386090aba15cc29884c11885) (ReplayFast.packedGroup 6 0x31049c052f383520d4c0ea92e787f60fdc3f691e0a59700ec04c4499906e25520b7c16f093140860659020a3e702d48f95281886e32ec96540c381862c1a903d36f2752200a810c4e309f93d5e34888ed121d330632e86f8997f13842f84cbd82ea3d5a061c8d9018532ee4a98cb9a522071250ec5c3103e184250cc5c3103218420d8c19710b9030e0d880c3197e32f466083370a52286450e902100fa02240498cb90a5632ec26f80d32656473427f811d03661ba407692e7092d40860d880c3197a330419b8529189532f6298852f197232ec04985c70d624e5a44dc89b063d32ae61d881091c715ac34c88f70c05030e061854f11c52e3e0b6802292171f6c40748e3997e32ac5c780c3191e23e499985b511c601ac085902102fd238e471890b1979323e2da860892172e3c2da80c3036217cc940860311ea23dc47c88fb11b64b7434c9333124e15b42b58781090a423c65c853b0aa2034c65d8cc10936242c0bf84b5191e1c2439d4be98b2a1322485c1590b12056c5f490ff0e0a104440948e391c62e3c2f9890aa11f171c358920709a932ae65f8cab11c540860ac815b09922fa2655cb8f0be604cc485d3d1034a067c655890b17d132762c5894f1029030e46c908f2042030c65e449986aa04c2061ccbf0186423c2f98b8f0b6a180c47a88f925ba4ccc0bf858902be056c9ca8c9c818732fc2f98b8f0b6a180c0d8806b211e23dc34c88f511b6040424c80c317d1423e84781b1171e286450e813302f63d0c03e8089239a4f42954c4df0a3d4a7624d8512a50b1c2428952838b86182a8e4c7e3085246da65ec155197906fe06f81be9437180c8e4856c893323d447b88db0d3215ac2428a1b1972034c99584fd0932046465d84db01be143a940c3cd0361423e0d883cd211d49fe41a88eea4cb4a740bf5211841a484249dc5bb2501242e49d8c8e9137242c44d5257820223d4304523d8fd20fea917c365049a0e72904c353072d481e2d187d28933126424d8cbb01e6137c29051ed8e0e10d44094829905222aa7eac4e90be1286e35884d2942f1f6c575482d83324ec2257c7b30fa5030e5c7882d197201c4037815b01a6030c2b58485095e4cac65d937b2771030e5c7815b0362286c50b817b026a0f347ea80c3108e00240cd80a3037d20b60358b8f02b606c410e8a1b142e12b42e386b1272e135c2698cbb093212149dc856b01c20394014813500ee20b441f405d80ba16a28ebc65d0cbe1f342d184ce9eaf05bc011494b8d364d3a42cc81710b1250e0ed9206832b078c0ca493d8f564d9a49dc5b524fd24e62f992a8926f07948eb492f862e4822491c5fb250900de3298036923b078c48e49218c8248ba48bc1e324c9244e0f1923c9213076492b490584523d5a47fc23123d9080e0ec820286a307741a8434d83ba0d321a5c1dd06950d3e0ee834e869307741a4420783b2081a105c1d9041508160ec820484f7076c13d427783b609da13ec1db04f909e60ed827884ff076c13f448788f2121a244c479091107ae0eb81ea8adb15642b645698ab215a20f7c1d703dd07a60eb81e8905f23fc4174009926e0022476c93d11d920b649e882c920724f449748d1927a234245cc93d117121ae49e886a91e724f448b458b9272162a474c94311d1223e4a1888e91d7252c47548b1929622c2448c94b11212306460892291e3230448948d79182235a426c8f3109921064798840915f248445748519242214230ec93b0c3920a649d88288c3b240c30e48ef92121872476c9050c39177647885dc91d723b42ee48e991de17722c5c8e90b1520be475858a801320bc004527b8fc606749b1526d8cda08260ec8208a4a7067c926c167039d492e2e59398a4330f0c97952018aba4a0a245c035091547d60ed924aa3c3078c92651db8782494a8eac1e1243146e60f1927aa35717f48ed44c98bfa13228bec1e323c1459e0f191d48e43078c390449788fe125a3bfc5610efd04c62b1813083fb077c0fe421983c2086210dc1e104350a260f182888c1f17e4307460b8bf2182a10bc1e1042d08560f0821484270784109457b8aba15ea2bac55d0ae914862fd85208c2317e4308429183c60a42145c1e305150a3e0f1828e851b078c14645238bf6148a28fc5fb0a3d14962fd85248a4f17ec293435d83ca0d72890c16b2371074e2fe81d2839b17f40e641cf8bfa073a0e8c5fd03a143062e093b483ab11040ea4cc383c649b2441c1e1110527e60f191f492930b0c900418d80464af40b2818c836306c458388d98b864a5a451c7d10f9e4dbc3d7934e90bb04cc0d941b191462e3c0d88b0690b31e649ad87ce836332fc0d88cb911c6072c03985b5235a23d447c894b1272216446c9097074e327442e8be90bfa067c0b981cd1e9603cc0858cbb0a56430242ec85d039601cc0ad817f0266459c655819d276210b464748d9a35a23e449c885911ea252c4a481cb11b2330403985b5102e330c3ed9121030605fc1d38133193a459c65589f917d217f40cf8173039a4e4c0798811191e1c4465d5167943206941a99276a24316d40ac858902b615e45f4841121ff17f48d548d980e616d4298868d0c1223e449c88d9097a12fc24d8485265632ea471ccbd0aef16f42bb41b1839628642e391670d5615540d887d50b461ecc3d884d7099e327403f91fb074e))) (q (q (ReplayFast.packedGroup 6 0x54167178e411c42178c2f0835f06da389c1ff8e47100e0f7c3f98c72aa0700bc0f454ff8bf617f4a7f55018bf617f417182ef1d36382ca7fc0b500c2040aa7cd4f91dae3a9411b8e56a9fb171495a54fb8b961f52a7cd4f91d6608ec72954f9846609047304389885e10e45f34387871216241c354f780564692a7ac6c1058e4782906c6b905ce0c8c906827aa9e701dc46b8842a75f206c9d754f18b8a4a5aa77c71110214c862de87972641132e2658659007e125aa76c5b30a56180a094c1290166008aa5bc5b3296d53ae2d98608a83f1f8ca0f54e982e610fc0e954e781ba06e2a72c5b30a624e7aa71cfc921de0ae48b746a98d521f4aa70c14b0ae945b649388fa9ebb0ce42394f518cbe198c4044f4d9ea208dc11582431e993d467a8823d044a3d72868d16d29c245ca7a8d0d11ea1538687c82b51f9d45b68b6910b05563f8a8b6c2a9055e3eca899d1332286441414a916ca26744cc14b82a921c944ce879829d2265533ea6790eb1f8e0ad48a554cfa99e0a8c14e8fb2a99f533c8854fab9f56440c14f8fda9f570a8c14e8faaa9bf45047df82b521c553761bd94db82560d72a65d4db29963eec1508fa6a9970a9ca6554db9fbe441c14f9144a9b3536415182b521cd53667e1829d1f5d535e17a8278a31f0a9c8c754d5a9aa535c8a882a31fc9535e15282bb1f7953568bf913f054e3f5aa69c66103f9534655a8a970a5a2a8250dc5ad14354a862d692a0a99f3f8c14f914aa99b3e4414e8f8ca9970ae486f54c987c241b2a63c27520d9531604680810045434611890d0a5cf06a497354c38a2252fe2e6860282db16940b68171297e1482a60c0f7297f03d401154bd83c2077c13554bb8c421c72a34d4692883510430254b987ee0fec0d6828ca96f17d430154b5834a06daa59c5d70a194b9e97381d0a963139c01154af85ca0bcc83454ad833e06da077d49501de1b16a4a81d303a205c436254ab83460684044807d004552a63ee87f6a94f02ac07e53cb81e6047408f80cf279552964788872a94714bc9cf54a1887a11caa15c7e3273d46a6a1591a8a93f129c0788520a93b03440dd52d5903a4b52a4dc7ab0af14f0e06793c2a9331eac1c554978aaa0482a4ac16d21fd524e03b8841122152463768804a91f1c144094b8f82e22e3aa46c06b09a1522e13a9154a9130a24a40548785ae45f416f5481a9025224a43912d056a3edaa44c29505560aa47dd5487853a0a7c7e45481a90243bc7d182a321b55206a408fa1055e437aa42c295055a0aa48a25483853a0a848b7548185320a5c7d3547fa8fe520421c842f180d52065fb843119bd51fe21a842b086e2fe28ddc15b2375327624d8c9ca8fb173c30246778cee19d42d4547b8be615b2a3cc5ad0b6216bc5e4544f8cae513aa3bc29d055244e29cfd39f0c0551d62fe844ca8e7057c0c04f319e5a1fcc79848e591ca4a1aa38c32722cd51be1fd916707ed51b6006828ca8d70b340c25411815e5042a34c5d10b9e46daa33c32705bd519645489548a9b153430750bb896a42ea99dc7ab2676253a906d20d112d480624f853d09ad124e24981532401518e37591bca89310dca245461877a1ecca19539fa73e23d2a2fc69b0f9d4a86950942ca8bb1bac27d53a1a742072aa2dc5c70d56133aa2cc6790435515e0068098a8ab0ef49aa54538e0e204aa28c0b50045513e32a8808a89b1a1c1848742a89710eca2552238d82488aa25c7b3077a4a4c1a987d3072e0ddc1ba80470cb609340fe54498872322aa23c7e3085e203aa1dd43b10115116057828ca88746b4a20d2fd11e950fe6238854a87b14e4291543b8eb21f3aa1cc4830be150de24284fca86b504c64d543390424b92a18d413196950be3cd87cea85b17cc301542ba54246b2a14c8df1025509e35093a8a84b206c9bc54238d521f3aa10c6870e81507e2179302a4ef0ef40d2843b06a60fec1cb837724ee1fb4107930ca83b1f6c3d5880f086a2f8aa0dc6cb01720a32949c5950b2610ec9495419833a10b40e15417914e22949489415929e31029a6c1a92699504e0ce84310fc64be2a08c6210519503e0d2843b2699503632e86bb0c7923be47788d5090d502e46f93bea813003406591fca80f1ac43ea44998932060a9dfc19d277d50160fe800b042d500e35687ce834f069c07a81cca803037c0e651c982c647229ffc7ab27fb162c4a753fba63a18129fcc3cb03154fde29493f58b46135a9f9c16b03254fc624f851e900346cc9d48800a7df4c7430353e38aa24f8a9f6c5a7031d4fae2f684fea7d301143318496960f172c35683d70fa9030e0618b06a7cf03c401153e5892e197c27f48a3902e228a9f1c0d309fd2c1e98c8b06a37b14e48de48798c3a21e29f0c08f03154f7e3d5890aa7bb1aa431e53db91ba23ea9eac14927a94f668e681b4831b05a40c640c38292030a9eac3cf03154f4602d8268a79317ac40353bf88624ec29dad247036d4e6647287f4a72f057c3d5882f12a620329cac50d187620329a8c0f709914996932856c897f12fc25e856726a14e4e0aa81b8a703083c3db8684a39306748e4537f8f321f3a9bec94f02be162a9bdc8dd10c5027e02f809ea6cf4ea42f853638f024df29adc6eb25aa1b9c2f584ff09f6011424b534f89c218f23dac7b506ae1dfa9a2c5d710194bf608092dd1883) (ReplayFast.packedGroup 6 0x9e4a8e826b1b761aeca8e85fb06461c9438c8669244223fc70e4dbb85260c8c39280d52a1e17f42fd80ab01f6013435d87190cd2081c27b8e7c84f317f477a8e8500a2080c103837d0c2e09e41ec83dd1e0e111c227831e8e6b17ec2fe8ddd0bfa1cd477a8e0b24560c7c1ec83df07ba113c7678f070726111a39ac5fb0d7619fc70787188c2b17ec74d951d1d2e23fc8ef8e6c806f17ec2fe86150156040c0308e1d05c23882002cdbd1c1a0c24a8a83210bf617f400282d905ae00dc30a80ab0222040c6d1806105c2368230ac5fb0c2a477c39a8df705c237d239ac2e505d639b230ace9b05ca382a01bc293006e3912088c5fb0bfa3ca201bc5fb0bfa547401b8e971b6204447948e06822354742fd861523be39fa01bc64703d621ac44b85fb1b9d00166de8e0d2a2a0a4c00282cd1bce365ca8e8de10c8e07ac4349217006e0444a838dc6822317ec2fe866d040e01340298dbb016a040a01bc5fb0bfa477c6e382eb1b7602d4a6b40059b7a3834184951506420a4c2fd85f905be02bc01b886910de21cc435921710b622f441c889723ee548c0028db71e4a54a470582eb05de3a147838dfb064a1c9439a87371e3e3c5c26681110aad37ee2fe844f08ae112c1c88edc800b02bc6ce872107b21b1c2fd87230cd21c7c39295072a5200146fa8e8305de193473d83eb1ce637ec1a5861b0dad37ee2fe837d0896113c204400587b20bac1748e0307d637eca968209000a0d22a96c5fd06fa112c2278324aa5317ec2fe94d6aa4717ec2fe8ef51b5a541c73c82eb1c02535e02b8102a46317ec38f52219cfe54b47034205a42e08128fbc5fb052639146e7ce0f0e3d00de0eb803703d207ac91880330c8e19346e74dbd81ba36f270bc45308aa3b4a707c725064537ae33586929bbb018405581029b9f385c78e4dbd9c1a0c24a8a832105260b5c6f58dcf0e4a0c8c44c91f703d236f40f54dcf9bd6375c2ce859f0b4217f42c78ddd03d6373c4358897063e113c22984571bb2374c1dc83eb088d37ae17682f31b8e53fc6dd4ddd8c8e19446f08deb0f7e37ba6dec6511bd6191c6f086531bba00ac0198d972a4636f26e7c1eb10de21cc49988f11bde373c7078deb06ea1dd478687f10f0d3c362fc83c9104d383e3df92211bc13836a8a8321052616742cf85f90b4217f42c78e0f1c4a3c344348873242e20e470682c7058a37946ec864d29ae371ca838de70d6a37bc234844b07260e441ba95290f32209aa94cde50e4a1b5aa6bc2c50bf617f4a6b8dbb00a6546c6f395130e3e3784197926d06fa112aa8dc0530606547aa6bc2c50bf617f405a80ff02060cb4198804d08961c7c1be8de70cde0822706d5151c4a3c3443492051c1e0a4c2fd85fd1c1a376c749924f1e0e47d4a908e02a49f17ec38f87511e153836a8a8f0d10d248142fd85fd234e0cb4197846901fe4aec1498e9d23ea38328d3c5fd2a36112a794c10501fd3ab602d80229c1f0c842f185e10822383c1fe83fb06a6389416382c51d5a10e421a85fd17ae519c2118c089d5b17f4756843717aa107c7944ead8bfa313c5fb9467084a3382707c3211d5a383c16382c5249e469c212843919da519ca93524fa34e17f45fc8bd90846519c60a51a78bfa10c421784192a4e3ca6a338bfa9c1f3ab4a8a82931b9a3aa41668eb70c9a07ac434886f242e22bc05781e305221c8431486331d763ca473894ff1bf20c14a938e0f041a5462707c4110b3e168410d837d076a0e6c752835508a20eac0118039008236940bd8e0e9e5317ec2fe866f0602081c0268053020637e2756d51506420a4c2fd8f291b9a3aa416c8e8d1d5a21a490291a71d761c7c3a38ec29d5b075c2ce859f0b42163c01b84f91d593ca6a8a82930bf617f4a6b8f0d10d221cc90b920511e23ca492782fd234e47d4a938e01065203fa927c64d249e3a5c393866b0d21493ea94952704c6094c747924f1cd954a618083051cda220c6fb55278bfa5496628843117a93ca61499527234e37241698e989e1b075c149803703d207ac01580330c8e194432695291c2e0b4c6ee8d971b7a548c6f54e179b6a385c7948f0d2a4715c426554d7aa2a17eca6b95232a4a1c7c3a88e9caa5b014c1035525aa4a0bec2fd871f06620cac576552b8bf61d2c38f55299e3a0b4c6f055279de20b4c6eb55258bf617f438f83310ea203fc7065523852617ec2fe8de71d363c7c77a82d30c8e0f7479281eb0d6e21a4902827905f6382ca90c10701fd535ea8a82932a42379c74d8ef505a60f7479286b70c9a07ac434920504f2535c17d8e851106382aa90c5fb0e9e1c7aa8fc66f040d54762fd87450e3d546ea858448aa3317f4a3f55178dca18f2a8ac3211c35541e2fd86c72a0d544e2fd86c70ce61c8aa88c3b3073d543e2fd85f915ee2bec29786ef15f954361b881b8aa17178c2f0950aa85b16b4a16550b86a60ffaa83c67f0e4554161b3839aa47723c443f4e479c8e3a341678dc89c8f0b0c1648dcc9c4f178c0da489582925272190c1f30526370416482d5059e38847208e2f1c4a54147158457064239147128e2f1c56115ca8343218d6e0b9c3958321112a225c90288f304f20f7c71383671c8e192491d55078d6e0a4c2fd85fd2a0e54241908895240a09ec0538df101a203faa84c5fb0e4a1c7aa83c2e505c237c470e867f23a9)) (q (ReplayFast.packedGroup 6 0x55b473d5573aad20b8c00294ff016a54a4aa88f31059655c4aa58da10f8608fc73a5571844e08a41158da90f9236c2ab4c2e30e6a554c00295692ade53fc05a8e712a523694118822d1d661f24752556f9d56178c2f08e8d07fa55b61ee956baad6222e211888aaad717f4ab28439182955a6aa98ec28e6b167c2d085fd0896469c91094ff0e695546aa8821f0452367aaa8cda1046a3932171d55305de00142fe8df905c6112c22491a724420a0cab38dfd2a86225caa882411e620ddc3df8e06aacf17f495dc3b908950c8617785fd0bf64aea171cdf91c06114c171956505d20c84a838df4aacb17f41929563a60a489a171ce030bc617846fb83fd05c60c92aa9c2ef2aa617f42fd83312575554e17787f10bf2554c4138e4aaaa717ec2fe832d257555163828bfea57703fc6f842efaa8a0bbc7194e178d6a1b5a177c2ef2a8a17ec70b8305236a0cbc95d51b58bfa108c2178439086a30549828c089c2f0bbcaa285fd236a4c1470b9227a44e2fec20f8bf6a44f109421b8ce09c2f0cb470b84371629385e2fd832f0e3e17f470b51b58bf617f44458325065a0cbc58b871f0862385e5ff8c030e0a3912445c5fd083210945fc436f8bf617f4196832f162e1c7c2188bff18061c1477a83dd1d350bbeaa282930bc61784aa983fd05de0dbc7558ea91d1a54641ee80a7077209dc70b922686df5514aa982ef0bc617841fe836f2a320ee470b846d06490dbeaa287f1000a3b8c1b78e7b044e087c1158ed51cba3c0c1b68f090fe63c2c78287551e190dbeaa295531d263b8c17785e30fe20014149859f0b42558c78391f5110a222c44f88c106de3c243f98f0b1e0a46d478695432abe0e6c16a8dbaa36b1c943aa875b1e063c0428491b486df0874ab295431cba0dbc1b18237046a384c764953d024a0f7c1be8348aacb167c2d0836d06ce0e6caaf55639dc6001410e85fb0b3e1684a9391df0cfe3c1410a87f31e120db4a8242efaac60bbc1728e92aac73aac17d8e8caaa7554c1dc95452aa600142f1859f0b42550c1cd82c91b75554e00285e32aa6550c16481b6aac309041218da8aabf08747558ed5044e08fc120955caaa7554c713555daa7a39eaaa9d5530fe255147868005043a178c2f0836b06c20dbc1fd891d2a46556c3aa954b2a323aac10f8e5caaa700147989543077254ec76153058bc6178498255458bfa551422583b92aa5556e72d8ea9043e39e2aacce8b1cd608947905553aa8a469c2fe844908960d4c0028e2b2aa60dcc1bb8f31058638943df82411c79554e2fe844b08920d4c2d0859f073a469c14180050bbe5544aa182c7058a554c135876709fd555eaab824504723982aabcdb10476367aaaac03b0135554e00285fd089611241a985a10b3e0e7410e8e6b047608e4aa3555183c6001410e85e10b3e163c0fd83710f6a55243e9554f859206e2aa2ce4b08ce38ac0029545048208fc113821d2a8e3872aa6c3932a79552e74187f31d11552633c886a8e9b17ec3a6871eaa8f3674a988e3caa8b392c2348e24aa8753e4aa395451d4a088411c9542aa8f53e410e8e531cae089c11f8e4d2a62367aaa2c21d043e08cc11a8e752a6236a2aa1c21d29f239c4a988da4aa83016c10b553f9cd63b8410e823b044208e4745953d842a084c33c805b1b6154ee10e8e6b043e08d47458db92a73016c109553787660d7c1ff844caa6b089c73c552d843a3b0c770823f0482089c6dc8f212a623a2a798c00505960b0ca968e8b1e620db47618ee1043a08fc1208db900b6085c33c8f20aa6708747548ed3047e09046d68eed2a63016ca97c679042d3cc67988efcaa5b3bf476182271e620db47705527aa4e0b64a8995072a45549e2fd951d23be548ea9195271c9a08dc73f55278456087c73055239ca63acc1128e70a9231784a484005800a02f47395515887210d45eb550faa4e10e42fe842f17b15426a848df7060a3a6aa84c2fd05f6382aa6bc4671c9547263d591c8a493167c2d0839b06aa0d5c909522ba492546a70bce171d52114475252218bfa0fac22451f788a238aa190d1f706030c84178830086430c8475551f79c163c1c1778eba9e531c147974e7d8b6635aa739c5e3036d383e2fa94129c1b1dd43c34dfb884a107c20c8c069bbf21a442d834a8e931d244384ddd8bf2373e3ff88269b8f38bc7128dbd88ae38aa6ddc3650371225e2f185e10b3e16842fe83fb073a112a435c217003218f23a4c849017d1856108839c86ff17cca0943258bfa33b42188bfa86470144a8f4301860a0c046fc94ff1ce10c8617982ed1c0653fc73d42cd84a209e602d867f042d04262fd85fd021203fa01bc3e106fe0d2a002d51506420a4c2fd8e0d061236f4002802b03d221a4439886b242e48144788897006e09e416f8de70d8254746f086470e3e1c8c39287490cd236ec6ef4279852638346de80052a2a00ac0f48869242e21ac44b8321240a00dc16682790bf60c8c38f8725064a113c21186148e43014410446158d8e17ec39186690e3e1c94a8980af0e42541c149802b03d221cc47886149b7712dc3494615859a167c2d085fd0c2a112c1f5873587720e7230acf051e06193434843239b7a3912135c5e10bf209aa13cc5e10bf20c7c191844f0e4a5424797826b904e1e64403403780d60c240eb829305b20b5c01b86150e6a) (q (ReplayFast.packedGroup 6 0x3b4c72d8221047608e4a9e8e7886c7087476a8e5d044208ec11c955c86030c0405f85e30bc20b0c1fe86d886030bbc05f80050bc6178475495431d5655bc164840f1b760fea177c0bf000a178c2f085fd05de3aa41dc844b1d5655bc20783fb06be549c75d8301244d0bbe08580050bf617842fe83630e3e1d2c3a78751100a0bbc22591a707220b0caac42ef85de4c1436cc40f1c650bbe71991b505dd0d8e2fe83630db23c1c20791b52ac51b661b186d90e9a1d8c78f80050bfa112c8d3839105863a141128e668e9b3cbc1b1c3631c951cd62fd8d010e2235d21b1c5fd0db20cc4085875d2576178c2fe85fb01fe1784719840f07f64c141b1880705de0c146f846d9800a08742f185e12ace392c13582d1058e0ee43e483fd081e3b8c72e8f03044a08f4aba95391b5d103e445956b085e55921b7c67f04290bbe2fe8c05086e33aa05fc3c9017d0b8e06881b6817f38bc171844f0216001410e829305de0dbc6fc95431d4a1b6475d80bf1d6609146d2805b04261cd474682cb1d6e20cc49040bf86de1b6475d80052a860b8c6fc82ef089e042c10e82930cf2085410b805b1b4a1cd472380a3004e103c05f8849117d1cd68fa8887117a102c1ee83df1d560e4c75046d986de3a941718df905de042c002821d0bf617f438f95070cfe3a3410a82172a16016c6d282451d661d34a48846f07263a841ef8d5b19f2039c60f436f85de0784171810b000a08742fd85e30bbe0cb4197871f0db20dbc39a8edd1cce07e4167883101763c7c1228db700b6084c10b80970c5a008c0a0816e9063001410e8679042e0064009800b042a17ec38f81e10bc2177c0fd82d10d9a4c34435894324911cd61718df1000a042c177832d065e1b6439a882b85fe38821b7c00502161b642fd832f0e3e0cb4227821d0526079c1788831110a20ac11d82391d2e54f417f950b06de2c5c78183df2a9a3b2a415ce8f105647d2442c0050bf60cbc38f8831065a087433c8215042e542c02d888504723a3c17f836f162e3b541ef92631d8922161968da305fe0dbc58b8daf07be498c6d34831843a20c476e46d98bf60cbc38f821d05260b0c16382c50db23b747338831847608e478f95311b6d1b6670d88311db61b646e94831843a08ec11c883100b6085c33c8de10db23c72418cd971b6a1b6601786b50c9a07c443988390db10bc610e8dfd1be608ec11c8e072a623662177c2e305de00142fd832f0e3e0bc4196810b1c8a1cd62fd859f0b1e2c8c38293af1a19119e2348e4a85e30bc42338e0b1d0a0bdc74d446788ce0c0c17c8df688cf37d417f8e6c85e30b0c17884671bea0c1473d84691d15119e1818dfd044237ca178ce851dba088473342ef85c600146fc8ea51ce208bc75982ef06060bdc75d95131d190bbe75280051ce208bc75982ef1d761d3423a42ef85c637e473880531d4a0014aa1844f02160a4c2f1866f05de47d474682cb059206e47388ea50bc2167c2d0836506e23a841ce8807070233aa177c885110e20c445e820b08160df41c183d928ea3aaa171c5fb0bfa03fc1968e248217554c712800505de554c17182f102160c8670e82271c55042e39a82e30642042c3f880051e1a0ecc233953a8e6b0014177955306420b8c178810b0bc6178417e8e890e6a37d4113821f2a3237f46f9835f07f53a2617e87f12abe3c34785473585c60014177955305e20bf42f185e12a320fec1fe80b52a525544192c36511990bf62cf85a12a210b8e2fd832102161c7c3f885e30bc217e441382e32ae61cd47978f0b1d3a0ff417e845306490c86aa982ef000a38047548edf1d121cd41dc83209dbf3aa4a9995351da53a26aa98ea905de3804002821d07660c84233955b08e701841094321800a178c2f08ee32a320fec1fe828106be53fca9495508217554c17780050bc6178408582f1064211cc6fa8227043e37f46f983b306be119c70183fb2a3111ce190800505de554c08582f10bc6178423995231d120ba41d9835f08ce3afe1fd95192a09119e1af83b30bc617842fe8467089a3cc41ff4e89822254a405a86ef05b5250e2f0859f0bfa1ed43bf835b089911ce2fe810b2aa6178c2f08943022254a405a82d705b61d5423a953708e5250e190800505de554c08582f112863afc3aa8edf1d12552c3f982291b693b7e00295512aa6178c2cf85a106ce0dc41ce954f0bc617841ff947508d93afe00295532a593a2676f82271d11250e00282ef2aa6042c17883212aa20dac7134321800a0bbcaa9810b05e237e4738832112863694111822d1ca63a941b68ec31d7e1d543f98eb69287554c1778df9022254a405a82db0eaa3b0a190ce71089e3acca91822f04623a946d2835f022254a47508ec31b9a02d42338e8d1d560bd41f0894285e3389410e82f10642381c33c8215042e0ecc02d8dfd047e3662190c21d0482090c6fe8d99076654e2178c21d00c247541098679076638f41208e2a85d355dcab08db08217554c002821d06420b8c39a95692ae653e4174957523aa19e433f876f02165414229956505e25402a82cdaf04863c0a174cf0b08a60ba4ab254f98bc6178417187352ae60ff4ab49553000a53e4aba822b2ae2044416d87551e0655b474b54f9843a167c2d0858f00c247541098679077253e4a8287d2aaef090c11f8ed6aaeb178c2f083fd1cda) (ReplayFast.packedGroup 6 0xc0410680af051a0dcc31980410286008a11fc9151c5d086611581111c96371c227825b047e0ba46d48218847f08ac0888dc7048e24a42278367112d08ae0888e4b1b8e39cc2278005047e0ba46cc844f0222371c72580051ce636c411f8daf04560d8a6d8c1111c96371c2278005047e04446e38e731c96113c00282e91b6236660218d989b63072c6cfce2f1c820adc70d4c798bc617845f0c1e503c60ffa47fc0af28d521c64388e9105423bc2438c29d056e3a62434ce251ba638ba112c1d911fd04464948111076a113c2f185e10bfa112c1fd8361036904460888e73089e0014112822b821e0cea112cbe1022239cc22780050b3a163c19e833b0226041c1158225039636c426b8e4b0eba1d446da88691c9a39846cf8e5f1be6377473348698b3a163c26b864d1c72367401581ef10d221c490b884118f212dc73f8e072a363c7a63cc5fb0bfa2f746298c7900ee039c0288df49b6b16742c784d71d063c747928f131b6a38246eec4b70606314a6d8c7630eb236867358f2d056e3bf2112c2250ec63a2c73582231b7108961128e4d1cc208c46cf42259bba36841128db09bbb088c11e8e7e97c324a422780050bc617842fe83b908960854109862900260a341fe484980b6025a088c1111252113c42483611c4d221611a8d9c8247048c71248498bc617842fe888507f508ae4948e73000a178c2f0804306be07f4a0883fe82230014088822b02220ee4494844f0bc617842fe87c92a460d7c424411187720f3c1d08005039637743e487c317c2205c0884c87a94a1a425f0c5f90bfa389418d8c65170a32145ef815f0b6a10943d59468822300140e5844f0bf217f4413872502223aa42038be1190e2e1c21285b502b6320e9778460822300140e58e730bf217f41868111080e2f846438b8718ce15dc2da8c830be65102088ce791dda3be40ec866d0c861a444869217040e23fc0298dad022238026eec005039624a49bc8ec31dfa0c342038c569ba70aa470d422b9d163b0c10f8229045639ac6dc874d1e4124a622785fd089224a26dec1e3051e18cc0114dbb852a396a135cddd04d536de7788ea9055a396a6d7c76304d536a62cf858f0ffe1f4a6d3cefd1d3a0a947964da59b4a369c73082211cfd369e117823b1c99369673a8ed7044a395a6ccc66503f924a64948e329a1b34347828cc31d260a7472e8d978086534a686c2a5056e3a4c72e80af051e010c4a1c62103f924a6227840e922b47dc71948bf815e0a2245ec65b1177010c0fe489f925246b2445c5fd12920c0422548879b82386c15a8e2e910b0e44225486b8cf20852424c44b07f520ce4198dcd1bae0aa46e248339066394c1578e5a90670aac15a8ea8906319e432a886a8ee706749d8474d8cb6098439ac03d03f90bbe17782b9056a3bc236cc35308950d8eaab83631cad102e438884100e90d8e6d4823d1dad0c86420887085df396c15d8e6485d317844038218847f1d7419e42198b3e17e42c788270ec61f4a0f8c5f90eba209a091c21d1c36087c11b8e1d024638f209dc7051e0d00be01780a30e9207c2091c6790217016c10c40bf8d6e09ea002c123000a042c05f82ef027608fc190413b847e178c2f0858f06be0db41b5932d05d20feca8c8e7b1e12384c764822904561dd40928daf1e06132c77f80350ace193c09d42e98bfa0d8a11fc21d0bfa0854109867900b60ba41af823f06c7535c225423f8bc6178475f4123800a02fc09183b306c608747158241047e551a1b1c005017e048c1d983208247001405f812306121b646de8ede82471b641b1837d05de07ec0fc81df017e0c240858005043a0a4c2fe8edf0e9a11248d3922107b20a041419507081622ec44f8123042221ac3b9894306961e4c39a8ece8247087410b862d0cf2008c09183491d8a0904765474d843a167c2d093050736103c1ab8ed5048208fc7818daf24e6552236cc36305de178c2f0835f07220fec36c436387720c062cf85a1073e0e7491091a685df02fc00282ef043e386a177c005017e387410e82ef042a084c33c805b060239841218d9e8603087411b82352a790bbe1849543043a0ecc1c89305081e397411b82350e9902fe08582930b3e168405f82ef06c60c048d39221073a541c4188ea51dba0b0c16382c51cae3b6c6e9864d0d6a00bc0f8887310721b54770872504d520c605f8301234e0d8c2d0859f05de48841ce950703c617f4224828305020f640858005043a0a4c2f1883103f207ec16182c905963a8475d8eb7106621aca86894290670df431686790422008c759812312420d2444f8918906320c405f8301234e0d8c2d0859f05de48841ce950703c617f4224828305020f641be810b000a0a4caa1837306ea395473382c71cca1e44419862d0cf20844aab8e610076248401189150246216c1a44833843a085c435805b0cae555a418c3630b42167c17780bf0602469c910839d03c617f4224828305020f641be8005043a0a4c0f3823b0472550c1b98375058e0b1441895571b6a369c6cb86790cae1934017886b03e21dcc6ef483180b600ec10b862d0cf2008c78e8de11d96048c326802f069249c40f8430186c60bbc05f8005043a167c2d0930506020e7c2078ed51cba08ec11c874d9e0654c46d7436385de02fc00285fd08960c041b1874d23ee46d4ab2474d843a))))) (q (q (q (ReplayFast.packedGroup 6 0x37c623f848301a614026f3c5fb1b5137960a481ba9bc3052498c4ddf8a9613f26eec71b0a4d376e12c81fc9bb3200c2f781b499ff17bc40249059e9a33fc48290d5046a3d8a6e9c47f0902172426a4dc59f56537a6e0c19d1b7710c494d4db98b1207026dbc3c51b6b0cd423a4db183ce532c15b94d887df0fbc2f84daf8fd220126d4c4830abe369e0d28da58fd217c26d0c5391b41368e2948da188fe120ca2e4d9d8b7e53826ccc19f0be1343623f8481012217242684cff9e9a3dcc8798223223133f623f848128b5325e2e5931698f3096c9af4bff84b622f2494c5cb0abe12043d9816b0b5124561ea92aa92274a840e0489791fe0ffa445c1f3064e09c2442c2d11011220e057891287f747441fd487183e60dd2434c5f7273215b2418c571092d20ae35093dc881f1b4c39f42fb9616039c58042f1a5be4e72091ce7302460bc42d0858f26ad0bc617d82f102460864069840f000a17ec2fc882b161e2afc20885b50cfe20c443485f5162521a630288f525ba53bc58048318b6a33442fa9413288232bc21d8ca09057167c2c793ae8cff173c2ed9346881f00142fe8ad686c7219c17ec95510210bee0918219021211b217bc2f705f63a441548e4e85f70a5c6dd42f79d52394c14e8e8c824700140918219078a072c178c10910d1048e08481231c362214712412384320bc41d9810902450bc6084954285d336dc17482a9056e3ada174ce530562399213cc633051908660028111018604247128e2f04320a5c1588e2111fe3902135ce2f0562390210cce251c5e0abc6e0413b9e363cb427b8dee821300142fd85e30bc2086409d841107fa103ca8c83b305fa0424135833506661c7ca8482790bf61c7c2fe8b23162e0f7421895451de909e62fd871f2a1217f474d8b23162e1c142188bfe84d7001409d85e30bc2086420883fd081e54641d982fd021207842cf85a107360d5c174950f04d60bc413c8e8f1c9e08e4438823b1b463a5c939883084f3178c2f0841107fa543c17d827905ee016c10b867906c60a741ee82a3162e043c6e243639da63bb411d8e5a85ef0d8c17b829d1b5a119e11c8ed285ef17ec72d8e67054a0f747328cf10eb21c1467b426b8276178c2f0821908220ff420795190766167c2d0839b047f0d940da41098bf617f408480ff0666543c11f91d51106187c0fe8362847f17ec2fe800b001a040a09dc2191c4204ec10c823f1c66469c17b826b1be10bde17b8dc1054638ba17bc0050bf617f46f88e2b021203fc6ce8333039609141168e3d1106387211fce33043211948d3413b827608640028467047e20ac17b423f88ce08fc09d82192a56369a17bce9b1dea0bdc151829d054a3a146f38e671e4a091c6cb423f843219fc749823f0bf6221e3a8871e8cff086423491a688cf04ec10c82791c8a392c23385090e0a19fc3ae87671e263a541528ee88cff04ec10c8111000a178c2f0859d0b3e16842c78b2319fe0ccc23483fd1d263b8c1518d0d1bb1119e08885fb19fa11a471942798bf61c7ca9587511b4d04ee10c8111000a17ec061813b08ca11a413c8c9116020ce438f8f29192d09e613c8f2f05fe3a72182c679048e196ca0242798bf61c7c19a874f039609e418282f71d1e08bc74b42799b4a09e41b143059d1617ec33f84668277001408880c3043217ec74983051cba04ec17f82f71e0e39ec33f824708cf085c391800b128504ee2fd813a860b001408880c30bf6079c182813b99222c0419c924f0276325a182c0050222030c2fd82ff05ee3c1c73d871f0cfe0cd43a78723039649cc1b783b306c508fe17f8f068433044400285e1043208fc18294f50d8254ac14594b9051a0f64982835b0026003400f80af08ce221c72e8ee31c063c1c6ed82b511160c0c73d821b0426187c10e83350df2540c3f8925a911754ac78385fb192214243828f010ebe325a443c30504320ba4002952b0d820a2c2f094b906b60a34006801f08ce02bc44344678cc2222c12d81fc860b08642f181b50bc200140db80af05120fec1b28e331b3e0ba600285fd05d22f8ca248431260a3232174c0050bfa10e4174930507110ba62fe8be3086a2f9211fc219000a08fc8dc826b022238cc7228df1060a559211fc0050222030c10c85e30bc2119c1fd835b05d21b04146801f2a5608fc3ac888711171b040f1859d0b3e252433086850c7908fe10c85e10bc6119c1fd82e92a560014360828d003e0d6c0f1859d0b3e0cf411f866104b618f44a4868485d3001408880c305de0d7c1b382e91c95119e00281110186103c1458ddb1dc61b0415d8f04849f0a24145800d128508ae07387111c1508660888005049e252410c846708d2367c0614219849e252400282190222245c360828d002602bc109843b0455119e1278949043204440028e6b08ce030c0e584651dc254fc11c843b1b7249cc1454467849e25246cf43018e223342127c24f1c950bbe1778dd71b8a0adc6f2424f8bfa11a42249221049d09ae2fd85fd2a41093e2fe844b0772225a10cc21904ae119c44542198bfa0864233844b076a0c0210cc59f0b1e093c129821908d21f5210cc24f02220014061922106ea086411f80af28d6368211fc005022208ae44380c28433001408880c304d61d746cf4111800a17f42278e731252044463c822b043208fc22591a706a6) (ReplayFast.packedGroup 6 0x199c280554d89be14d49f854bf90c6040446e88f5297e143a260c63d23a21302aa5c5d10c05530e431810111ba23d4a61554982aa4d92aa3c5d711d535ce2988d729ad314bc6b4408d87960232058c59b02d202c2aa2c4a50b51550e46f81c6aa7f1214099856aaa7b1bdca7c4d738a5635ca5f0c1a517c154ee150905caa6f420484b55358bda0532331c0490cc554ce1068068aa5b1004a95c31b08bd54a6987845ea58714c43045081a5864202a93c26f245e099a460d1bb270a1744759487f918221faa91d3fb1191548618e831119d1035606a86f72921546e3da91b3100d54667a59043044641520d5c1410355544e0b1841d038954468b68740aa1f08a4191550b88a211548394ebf9d7e47ae06791ea9ce30834738550988a64262a83c1e503c60fdaa82c4212615399e0a48e668a87150c305550181be3abaa7fc65f0df153e606881f306520b7aa70c6d32141537e21c8cfaa9bb18a437c4d59a9ba14c42958d58a9bb35342978d529b1b5374298852b1b1953766c2852f1b014f8e2f693e2a9af17b40db54d38c6a1be2942c49b250952e620287f8a4bb018c92e53478bea4d1a75bc5f51d6d4c660aa9318a7cb100c2038b049d07056c0b18bb2835706ac74152c388ae429a0a6d3e509f90236046814d0315322620e81632585315e6448315063a315a644cd1706223222a59c61d125952c66b3831519f1250e02180af0592250c14654a5889242d2a4bc5510a05524626f853b09fd520e06e8b0ca8d7100c853492f925e3a6c57e5295876e4a52a34c28107fd519e0999318a65f018407c41c1a65e0702a2ecac1062a2b42a2dc5970be1512624685bb247201fc26853078bee4c1aa0ac0dd0375504618a845ea80b4ba49e953ed8a6e182a9f3c1a527c303740db53dd8dde037427f53d38bea1812675c421083a33aa9e8c421062a4b0a9e2c31b081d4ece18a8b1ea75f0f2c86a4fff82923ffa9ccc7b727a54dde22390b4a6cb06940dc535782d60edc0c8534da6ca0c1a95dc4db11d14a860738ac09def0d4c4384ebd9dee3af41588f26a52713e40dc528d83f60b6291cc48124714a061a983b506ed225e3f481a506a6225a939c3b524213aae7558b6aa4e3231c230526f91d2217a92dc295221547968f281949e4b0ed40f983291e49493e927831506363252927cd13061a3362924d2491a260c7462a524986220c54642523f8aaa046a231c31708c5250622e928d118b23142ed894081e303c401146d987fe1b641fe5227884210746735221906a21f2254c4a90d093c6e78d883c81e332f4106807d01e2129c034521b834617c28fbc0d106520b5a8fac09309ad47b6210841719e937ce31b8633090637ca6eec62d090218cc2418ddca36b02ac8da51d78b92026a8eac2591e0546d602b80f881230244a4b51a7878a0c9c23a45dd8b16177288cc01303464f121c5d417086e0e2a879c371100d43560f9837aa0eb53741ba5025815603e27d5c6210c461fba7b9ced7010a09c27b1c0650d013d360aa81ba9e6306bc2f84f2fa5ba393a05cc0b905213cb615491129e531b041474f2580fa08341334f2183be078c16b4f1f8b2616541ce4f1d88d2425a1f4c19d0fba0fa278dd21704053c4e0f994669e1b1b041484f0b865e11d276fc5950b260e7473a8ede9e131ddc3f74f078946021426a4f0580ae025a780cf0121253c0e33282cf11753c06812817b1e8d102690d8408843709a410d82709dff163c2f84ef98946135a621c437188503b607693e69deb039c5ad4ef190c25052774d14b22720aa48754ee3894e149a770c33908d93b7e10680229daf3b5c1384edd885a1dca76dccbd27813b5e9e8809882df06840b74ed5a8262b12769c15525e1049e0cf90ff03a202ac0934ecf89f2134a765c5c925e93b26048886582922192762c5c9007211b41cf810f04a2016c04d421b80b6086a761c1df06e53afe8e693c49d7709d41f34eb7a70a3ace99a92c69d570c545924ea5834a0b8a750c31b08c13a76201928a9d370c7418d81ca9887057c6214e9988024a2a74bc19d082e4b0a2dcc5b90ae93a4e87a883122693a3e06b91ea9d17068c06481b69d130ed40f982669d0b12042af85a8831b16540c64e8386b205940984e7f8b1a166c0c74e7b8b264fb273cc5ef036539d60f281e1073939ce2f781b69ce3128c0344e6d834207941ae863723990efe0b5808f077e064a733c3cb27c139961bd83730ef20d724edc9d913b6008a4f8c9f113e6008a730c1490796063a72fc1b5028649bc0db4e5d834a4b6a72bc155265905c620c841f164d049e0b88127004539560b192809ca719548eb488b878a222a727c7ab23d9286e2f98a1a90630a54a4146638cc620c2726c7db251d391e05a82889c8b0ecc9494e4188824d3271ec1e3247d238e2d685f311c538e60b391ae9c671c14a5988109c5f1f6c21292f89b830f9445a88b3252225346e04e2b8a4a148c25394b09c4f180429888fb124e1d0a475c52b093614322c1c1010fba4abc0ce858311d536960d485fd1b4915d60aa857488a741d4228845320e1388640d80d31c3b06dc2f793769c37206c709c7991011382e8e48a60954f16d42d88aa69c130ce4703c82108e9380e31986251be21be46fec47f0906034c2a884fc9bf30f1c2364df7829248626fac47f09064eca6f9c7ef0be1)) (q (ReplayFast.packedGroup 6 0x17bc0d081af016224528e5d2d10275020e0b4808323953c3e99b85f116b23c3ca8e87051e2d04ee09d8accac4b1d845715623a95a4bc421e962181b2049a09dd61b16c65854586881b255a2d842da813b16a2509459d962111ea18242978b592a9a47048f9906d04ea2c7a09dd61b16c614c496188f52c422cec3f481a51b5e04ec0db5621a5ba36ec9ce8ae30ec22cb2b0fc3a5126158763ef939cac371bacb0cc799102e2022b0bd19322160a848a55615ac2a1e649e4561581ba39cab09d2dd2c23507c58f539ba73636ec47a560fa3922b8aa85c4251b724eaaa84c423163d1ba6374863c81b71e6c32a87ce819b033406d802291df11e44774453aa12114ca85908aac0b13e42bd521d8c9e4872a6cc4b3090d48762b39237243a1e321f0c567246e48743c443dba45642641ed83e120b9532e31486b28b9305ac2e49398a4570f6c1ef905e83df48ac0f754738026003404b4fa1a996536415d82a51f41385e3958e168273049409c434d8eea0d32426c0e9109a2222a24c3812c09408611081ee92770e9498d4493874a51ca094c0e702c60712045c121023a06dc0dd808b00fe04a20a2c54b092624ec2469021028a51240ab560d81ba52b2b05c8f525ba507ab04c057294d53260a880d703710e2e3d5838aa23742d4a649088846b088c11a911aac0f3e0425a918a9e1b005400d80fc84830b5c78682de846f08dc1205605a42e216c39086190699580e2e583d50326063c02b803b025158060ce81630852071a9eec4df0a724f72affc04f2bfb009c03b4fa38c8219b425b87330d2521de3228225090e234443b4825816a0a4211dcfa304751536412854cabf71b2414755f98bfa067ca1c451191b64b7428855f7884a1f6c40888df27614d0621f9340abeb17bc0d080b0ab2b1ec43d7863d0f2a5652af9c51f0a46129c07c54e38b961f4281fc05305d6081a120d033206e090481f4faf833e07427d1cfa31f5e0aa41558fde9f5f3e8c7e682b529c53e8e15b82b9055a3f2211dc23b1f4e3e8c15d94e29f4f0ac47d3423ba1ea3ebc1579106846f08ec11b8233212108ee83d823b20e157c63d5838cabdf1b2414555ed833e0b8a2bec9251256236c98e86070c1217342be850cabd7108ca29530b88364c2a288c5130a2216149a255e98b4a073261dc1c50386161c2c485d90bb6145461d8814abcf12d424353efa7de393aa7dc3d529f54c6e209931aabcb1d845f151e18d824782128c19308da016c1288216abc703cc64855e1834a032c06e946eabbf067420b81c2abbb1094ae655db82d61ecc1e18e74a73706743f1939b0c114f1e2e593c6ab9b4b7408095ccaa9707140e185812a95530e43194c311ba15f4289555f8bea52e292bd2570ee539b60d28e6c9ca7171c729547b8b5a51ea91ac5ad2abd02e636580b8a4670e4c1f59233246a0a4225fc5b7097d252e40b894a9c5f17d471752658b624992a7fd4ff09f952362468493127616ec8108133028a48e4a46817eabb339e440155d7ab562e726ddc19d25ba04043f18dbaabab10943828db8aba710948d687112b85571621287052b8957460a49364ab9f0524a5f52f7884a4bdaae6c1c3038a176c8e155cb8dde152427f54bf834a539a9dcc8f5297e236c9dc5339a6721822ae4c52f2789571e35687d4ab8b46b4ae1c8f51b73040496e88111026176c6dc55c1884a230c46492ef25ba4c74a3e91c2ab7f1a347134fa785663e9aadec82b04e156ee34f87d4ab734cd40bf55b78fd61fb441591d10f621f4aadac48308fe1402ad9c7db0ff156ae21c95aaa5ab1fa496a55b18f024a1aad7c5970a4154ae203952aa45f0ee4917558b81ce562aad6c781127156ae3ed94ef1972254c2c095a9a63a4f4a65cccb929dd56862d98bc69973254c0738cb8a7b7039c72a4ee390aa4ccc08088f92b41143e9ed850e927b0e9c49e4d7389be3b8a6b4cd691ae635ba6b4c5311ad1569e21c95a58e0e19fc40889532b474c7494895a1a58e17449d851b78b6a056c21b87ab288219fc2e891b6ab3f193c016927eab3b16f4996522f8f660dd43e787d10cb616542e3839d245e12aaacdc6ab09a53ade2da8eb6a7df4fbc4a9407180e204dc0bf5575a7a655d2accc43929dd565e00c801f090203e429055958d4a1f3aac9c15b038956462da93d2ab1f16342c791e4ab1b05440dc51cfaa0a337a1e5c3cb239d0386070870f24fd562e21081c4ab130ed4ac3c1f306e556161da8270ab0703449b25581885a3462abfc52f16b155f637b82dcaaf31004abc54398abe50e2abdc2a3227155ceab98b5eaaf30c3422f55778bea1fe2abad1ad16c955ce0738b24aae30edc1b941bf837e046aab7c13326c955b6280850309be155aab5c449073d04ee36780bd09e213dc09d8f190be155a62fa92869d87079476155678a76559626f8522a7931bdc40345718a0613fc2b893c8aac71f748e3c5f527a6471c3fc556188422c52428c85111a5557e2f98568aabb158c2b0835ca8b7137ca2d8526a9731f7436994b8a39f02548e753e38dde4f8a950d2a1159550f621c8b9aa6bb137ca1e53378bf64d72921c7e90f424cdc2c79242aab713dc278851eaab31bdc9d394e6aaaf168c0345437a86e15aaaa9c693090e5546468890e917322e443b5243834a1574aa48155248615ea0b7c14302dd553e06e86f505be) (q (ReplayFast.packedGroup 6 0x11943e789a10cb6096c234846514822cb41968c9526be425c3bc90a6965b26842348b3b16592d1e1b281ba9677096c1688759067d2cb686690a7101243243f98d14934311a4232837513422b8c3bc8c95064e0cb462a87cf24c64d645d183a719ce51542e3809d2a312b8e23490a6959b08e411690d29343119478e47798ef211a423287cf0526290c52089a11a2a50ec40185ef0fce06dc41580d3067d26862348465080a33d421d8ce726b22b345d147798ef21dec315862308d211943e894e30b8e2e8c1ab835b19ce2684566c3a7159a31524d0ccf513422b361998b20934334145d1846908ca1f3c62a86b300e60cbc19c943b192a027468a84051eed190e37b91be891300a432184b50ace12244ced5510d29266e17687128a8346ac75f445b877a1ecc1cd43fb8b6a15e2093c1a902a2049c0db42518502008a0e7c39b0f6e094209dc54108b62d1c4d0899d0792073c21d83530f664ad49db942502d62b8c5b28acd027623d496e8dc108760f2490487b306a63914a2a87d50f36069433c83fa839f116c5a383c90a822cec5b08b2d0f56266c56685b5039e2c7c5719379086e15e45b24b1f887a11c20e7c541034a2cec5b08b2d13362b342da845b168e1eac4d0899d1042206c5b18b650fb617d458f8e4f086a254c9cf95a30a5214bc5718b59087a073c97884df02a205b2981d5a9128937064108b63142e2c7a09dcb3b16c216d409d4b3b88b64ab45a3454188b62d1c2a0951c95f325344598930827704ecaba454195f22d8c59d8541165a4e744a692b12c1e2cec09d8b65295a557ca414af996761504596939d129e229422d8b471b820f141e38af9159a057c49e8b1e9b832c7c59d8541165a4e744a788a508b62d1c4cd8acd02be24f457c83351c0d150659d845b168e266c5669625033a10c49a3854096a3580c0e94b0d8fc606742188dc0933f568c4a9941e9337116c5a38de510ca00e40a489a1133a4c9c02c93d892631f742028eba8fef1f6c98146578dda586222dc13b08b62d844cd899f16ca2c7c4988b3b2c2a100c3fb8657159924c658f8b6508b62d844cd899f161a1fdc5668931165a195e1e1845b16c22d9458f8423254a1e044cf899b0fee2b3432b8b630bea1ecc2e587d30d5a1aac57c8b51062216cc95fd52308bd4a762bf93fa8fef108c3ed85f50b6a18142bc88f511ee1ea43d292dd256220443fc87f70e1a19243c4d4b30f112c3694e8b2d161a4b245714b0d96ca101c5868b1f08b6195c5b18b612b564f745ac529d96ca101c5868b1f0846116c5b087ab0af216d4ae78acc92632d943ed845b16c21eac498841f0af20e841d185b315f24afc5a84a1d8b0a145222dc45b0a8304ec5b2445b8fb6116c57184250b862c7cb14895111ba15045b187070c1614a42a3853716a22d64073929c8a83207c50e94fd0a822b345ac815b197158a657594ef16c62d64b08c54114394ece1e681f3105609a2036c06d24fd4c6e40c9378a57336e446145c5997e18f222dc5c51676116c9648b2ca56b1ecc95c445b8b864c6c95b8b650b8a2cec0d4845b080e4f84586445b883e4adc5b293df12aa232c95a8acd074a4ecc22d52b58b8a47c459d45c58b8617145b2881925694c6e5b18e61903e4ad249dc067042d17162e281730b86183440f8b632c22254446e84c90c16430406f85290a6e2c7c5a8928516b11716596841327be25544659615165a4c6c49d83a3159a2be42e291c915c6059c7305615965a104c2018b610bea589c56696152c3a4c6c1d18af9257e2d442d993f785e2181295fc5cb0bea1ac404a93df257e254c3c0931d24a24fdc30356278bea16d4a91893aac2b2d8459683a12636232498e93d30b6a0f3c5665613862a105422f551da55a2d82971cde5264e3a3c06492e28afb15f439f55098b8a182a993c14924970f3c955465796ca195c596841f2495195ea8486568a23144447a524b96c21f6c59693df0f56255496e88cb0af24c9ca9585b508062c3456695cf1675195e3d9844f0e4a209c5b08b650bea26844ce961316760694a8e816b276a0f0c92594e315c6195c98783532a560e74586867923a60a0c986551d96ca1f6c5b08acd0b6a55d447a92dd2a3a2042b09cb610fb6100cb099326aaff0ee442c530f9186570498792dd268715fc9a1551d8e0e2c7a9dac44124a5472e40b9378922b1114929474382e643fa09dc13b168e1d0c5668915165a0e9420f9615161a586c5b1831b08c2230c96e8e4f163d24563a189151e1f170c495c819262d2456566961b16c604ec5a38b61122a2b8c212867f2b46254c5758b1e922b04ecb0d8b632c2a2c3448a8e41167524565a384192a5a584c46147438f320f3c2e5961b16c604ec5a39615161a1d0c8df880716761f642f787e70fca106448a87d30f46203c4aa88cb2a5924564d0899d105605240dc88bd06f51d0e95b85cb2c2a2c34b0d8b6302762d1c18d89a1133a1b3c37886750ff61d0c8d985610f5e1f4c3bf8687068e4adc5b0961b16c604ec5a39615161a24545718425125606dca5a819716761f8c2008dc0925726844ce80d91256178c0d081af01624aaa495c4f109ee3c3c99b957e922b17f40cf93b48e872d842e587b10fa61a1c34f8b510b6614c43a1892b263a4b0a33ac8030f9e1f4433a93a8827704ec6f2813b1342267406c91cb0bc6) (ReplayFast.packedGroup 6 0x3cfc087810a824b00d4325813d243a0f8446a86d30c322444347410b8136027402c9326806f0a9414d90731e064294149804303fa187c45e909f06d60d948459085006e12b425a8f3f021e052404e40378eea0a9414d90730c960a4c0858f3f021e049409c87250da60d143c390a708d224b484c885b006d04e634b822f2a824132092c7750c9611e435b81db121a216c30e80370cd642648519255214d042e325802d048a121c46988d5126624443c386d30d2d000ea9d86cf052640c409c84ad024a4184001905b1f224174158905704ae15941b5901a80071b3ca9d9031027212b409290610c961224245906b05263e4482e8043117a0ac43f981fd20ca415c30f856520360d9482c87750f0e24b449a921710b6235426c9045090e000c016834d1e720df40854565806a5362245c2930cca07f40218f90891304948308139095a54ec818821d20ba0ac482b8259048e3ce4822802d00a2240ca9d903120ba0ac482b825b20ca091c822866d024a418412c8f39043a1224835413d806a48da092d53b20620a4c33381251e72376c24541258aca416ca9d9031052647ec10e8139095a04f4835837106ce406c82e9059005205ec158812520ae091c82280510d291596a9d9031052647ec12b848a827b54ec818829323f604f48228247091504f6324953b20620a4c8fd821d027212b4028813d203600a40bd8079108623c482e82b120ae096c9209064827b1924a9d9031052647ec10e8139095a0d9482e905905620e0482b825b20ca19b491d926c827354ec818813d1e72122c7fa821d04b6091c12b9065208a416c320866d1c1a4184333804b092e159409c906b109e0d9482e90590fe60e043c68721242e24b2427c04b0cce04e4ace84968273012c33384970aca198c1b3901b20b200a40bd8125027251244274e0d891654ec8188ff504b6419412390450cda04f479c805104ae416c10e802d096a4174244906b12070dc41b3901b20b205ec092869580f2512441e4489896a19043f984890d2a406c48783651206383482c4ff5aa7640c436782931fea419445e8f909feb04f479c953b20620a4c8fd9061005a192c24586cf096a573c1b8906b06d63e4482e905b0fe609147fa8c811012386c40b8344ab9f04f479c953b20620a4c8fd9061096a00b424586cf20363e44a6cd1fb20c2192c781906b0ace48dc469893320ba1fcc3c6413d827a122e82b82b120b904f6a9d903105261b3c6ed82590cca199c83590611f22043c04e81790292406c24580350ace04f2255c25309553fd608381131fea418c02794f329b1537608983409f2353747cb8f91054a3e72abcd03120820a9481c5575aaea54ee15b953aaaeb419c14e90a0aaab3ce41518f3e9bb700f46ed5551aaa240c415a905caaa30a8c14f9038aa3b0dac0dd523ba4761a52a8cd0650546427aa6ed4dd20ce0a8c85054dd85760a9c82e54b385324172a41cf97052e3e42428d5510d2d04f6428813ca8eb51d4a419067052e4282a41c2b105364172a3ad05720fa0a948394ebb88023aeaa2dc4251b7151564a6885f0fc6470c957544d8b8e1ecc1e09406a84f411c81982231e7550162128db926d506ce9658099007206ca9fdcb8f0b514fe62128dbb08064eaa9dec7e310214ede38885118a2250b250ec5d714394d16201940508bd39be7518e9f070239ba966c7e50f692f4e3d081550af62f4c40484f91cf149c6a76871111ea236c96e8e67a68a23aa0aec04f02ba05fa6a0c79d2b3934f635892cc9a73172c1e781909a57137c2934d218872070a674c6770d6530463c0923496632cc46084bb18f32202440180db284e1f3a598cbb11a7a15dc69c85f3282634843de8b3097632ec495b8d4097632cc45d893f8994f4ccc9384bb1976230469ac8c1098cb067c28e4bb1966233a46958403033a105c6328bb1268e236469e4c6599d234ac99388951cce05646538c65062e0702955d3bd126133a69db8d4125562ec49568d3d0b6a4d6460893d311ea04045988ce91dba4fe63de8d20a76f4d6440d942507921134238539f833a4d1a9acc19f0a3a2cc2955cde1166106368968469229501ee2e580c5019e063403d8087257a0594955418d831a064a97ac42f0e221f8c40a52cd8b8e135a28cc5190e3d4ae6a6b8500a4cf10bc21c8bd8a4c707940f0839692131914af34617a42e48148f786171211130e2ce85910b4a165c33b826509861aca131c2630d6536be38392b92a091bb637688171b5d492e2fd945aa20f100cb09414182ca050492550ef82d24d42866c4152af105f60be86049e3b25242364ec593f21b04934828e9d7f1e641e694029b83206c70d87cf08ea1b3ca264c95802e007407e4c5582ce1322497c16b073e064c0c7805b2aa90c6649780c315e60c645a54ba382924fe24f0c417083a31624efc19f13c2277c8e64b6582d201725b1c61f29b910a66768bfb08523382058c16501612d863b3834096772cec64a4b598b6e124a59dc5c3252e2c02596c81f29f92b8e2de849694831acc3d9926690632904a4288312259290687791070536437a4d0c16b078e4bd44328de50b263b123bcc77919ea1ef459047798ef2268464a8ae3080a1e6468a49a1865a2c822dfc16506b9052e0a48de510ca47541b9403f8b7e052c4668d9d259a062c0c781bb28ea00fcafa477988d2)))) (q (q (ReplayFast.packedGroup 6 0x10643f185b9139227dc4a9931d235a18242978aaa93ef4e744268b309393171c23f8481102e368c355860909aa23d403592dd101e470c3d1818307424b920bbc5b9082e4c4c433895502ee21363f193d682ef4c4c08088f50aee05dc4268aa7139246b43048aad13cf368c55549c9956e2ad43cc83b9102e195ca018a2d141226661d48e98909b47244268a5c82ef16e42e185f92626219c4aa8417037a05e43f1881113321c140bb892b0b86398455c49998f4610644074947833a46a2426d1ad14c116e655085b9256e2a923bcc7b318f116e655089f7150a21342dc893f128e040496e88cb1c9a29643d985c318f21de40ac89e7084a516c0e2846105e628f22dcc9f7150a16e420384031442266453845b98b722a7c2fb95b31542170c4e48e611545272636786d314420374ada45b988fe16e4550484d954211fc42685b9153d213666489c913ee2a1455085c3074a29643d9877913ce0ea4503884d154617dc64c8a71147a0c54383950b080e28844cccea5133132662018dbb27f2067449f95f70e5656ca550ccc9139227dc54286330c6e2a842da8c99154a4f4c47a92dd1c9a296466b89e72592336e3f795f899af28f464c8aa51992272455085b527a623d496e8a17133237f45514c9993ee2a1466b8a71199227245508c99153e17cca0989e70fc610648d688f525ba4e7452c91c311f24ccc3cc83b919b60ea45038a3d283e2a8c40b940299b7067c66489c90b6a4bb266bc9f7150a33460888da89993334452c8c3d13ce47246644cd199a24bfc5504cd188fe367454f85f3187a279ca098cc9a3e229c265bc111125132a62fc8da898f317e42e18e8493ef27dc5528e21133127de2bb8a9f255a2a841e48c7914e232a44f392e114b20694241855f003e10ec1a9930513ee17c40db83f7058a459a654cc7914e24ab455092c91c7229644e487ab07f610d451e4ca7aaea55e263cc7f10abe0f6463c89e70bfa067c6f94c79a55a383c5504a45886a526a4bcc7b30ef317f40b98e848dab179c2f085a88ceb16cc9c846598d6a193436a91f929ed1536632843f162a31943d5854d187a2b022a6c6590a9a10441fd4659a55a31e22a6ced30a9a19d468b854d148e291470d83c91626206c0cf81b705a6196233acc650ef22c94632843d087e19d46538ca919c919d6294853112fa25e458d881b0792386c3cc85c71ca619d2653cca7273a33cc654d42d07921e6447d89271b81329e4a8892707921e646e04779a55a1de468a8b1390362c4a30cd5191f3515362a6861898f331945904bf5a5e203d407b93608c3331e45fa8c650c322c925facc65087e104458a8c3d17ea2b02109c213193311fc990461990420f2430c490ba7a615fc4854c7990421de458942138b7a084a5fac5b529352e669c5935e89b30f1c26c4b13879211d2517c81b0f32386c3e780db0d1e11d24cec26728b209c249ac3150ee109fe40b827e9267329c0c1490389ae134c248923889d713ac2f848d38f264b3242cd2b7060121363d983c110b115ce5178a310a822c42180c301109a336a180c933195224d45fa8301259232da180c903173216d446980c30602337449a8bf50ae6182447a92dd283e326249ac9031732234c061830119ba326421095a491a72c4c46987bd196d234e4998ca90ec22fd4a0985f311a524ce4998bf512062e6442691b719b515ce2978531162633442b98cc892673194589490988762682481cde1162523c6a2d92d6839f0d4c0e79208829f053c6a048d582c6505caf848d38aee335a180c8d3060232a40af841f0f56213466d857719ae32648d688f51202311c96e88cb071a204c1768460860332644268cdb0b6a108c1808bf52b8219fcad184610aee254c66b8811235a0bccae688f4860305cc211884d19b615dc9648cd7196e46b43f1830091a70e9465488d317ea4b2465b87e3083232640b9884d19b615dc66b91ad060323d496e881106022c4c07984c891a7213466d84250cfe568c4a985771022335c37d91ad11ea573406f8c9926ba0c0243bc41f25fa0e949b548598b86207cae3484f9b764eaa426c8d916251f3626687d28f1b430446c8b088eeb0c5459d4771a1962042390c1e103be09a212ac39d04aa54c2362c7b10d361f5235bc7b10f5e1dc4a06876e8d2f057c49e46959ede3d7c10f8f528d1f31e41ba46198f32186232cc47510b21e645d88803067e17bc28e4619a87611d22b2c02d121105de00c802102ee3a12284cacd1ec104a6219812889b30524761448b8a9613fa244c07327450f860ce91ba84ff16f4990879726de1f3432c9370848b171c355920084274c843cb8f51240d07260768e2a827b2334978844c8273085423982130c5a002c3624125a66a124a059c1c90166029eaf980fe800754ec00186cf2af100de05382ff0a12213413f4003824a00dc001829b054a1b3c1498f91213641cc845866723f6376c10e825b048e3cfc84f904d0cda014427a909d096e3e8c4868911242e21041048381210a0d9480e817b005201e2092c03700060a6c152953b0d9e0a4cabc909b20e6095c8fd40378c96000c14d82a52a761b3cabc9073006e087412c825b048e3cfc84f904d005a12d4336899d1211042e25a802d10ed00de367953b2af23e440218003054a0a6c8398293117a3c0c84f8037203a429409284ad096a) (ReplayFast.packedGroup 6 0x5dc0a58a6e82ef16e404a87bd14f214bc48a8de1138211fc0bb88db11ea52dca168a81264229ca0bbcdf10d9e034c24d893d0a5e113c2da895d08fe11dc28988eb01be175c2e685d3272e180c52788f511f223eca7492dd274a249c71089dd12561cec39f8a811c0656ac3d2868b052605da48ac7bd012a2454533493d8e1228d2495c7051ccd245648a87bd012a37f40a58a6f1ab253ac47a88fb124e4b7446d80950b7224ac0a58a6f093637c43678dfd14f21c1471984550e7d24ae04a8dfd14f216e4319862d07721c643829094922b1ef404a85b9149e37f40a58a7914de356424d94eb11ea236c96e841f1c65226e0738d209133120c2af8da527ce380a426c8f7258d20de3888435202d1dae8a39137055243a2397d14122620aa4871470f833e17f437f47038be604ea37fc55f1be51a2629789ac8297034c0a546758826251a31dc17303a5181e8a591730536464a2bdc1550af5144620a8eba87a7171c1e9940689bb1d849ac4399a13248ac843431f82b6085e65c8a4282ef05dc37f87030e5e241c33a889900e60c7a0bbc52b093623ac39d84dd0d1a1a2444d414b88fe120c6ef409582ee052c4c88095002200644ef851c812b02540bb814b1386181c1cc8a868297052c31d821713ae1d845194217829618ec10b870f12fa10ac3d585b50fc616e46fe876b0a9a3ebc52380df0a5e1c142888577147d1dae4f794a30bea17cc41b470f8296181c521463b842e052c3038a43073310c40ce85b5268e4ec4080886711ea25542dc884d235a18243b5870e842f052c04a89b88297052c31686330e46007c2dc8019042e040c38882170c660f6400f829120d23ff413a80e7295e2754196907e842f3884b068e02829716e404a8965042e25b43b0814b130a0f4c0af87ab12e24bd4a32893c842f181c4d3809512ca10bc0ce899f02b64d1c1cc89b2829718cc1ec86370ec2052c40d8cda8297181c4d3809512ca0f642dc8637004218ec1ae898502be1eac97a894d129e4ac4452893d12e2469c6db8975145e26b4aaf89b281f736c47d0409581f602540a5814907aa0f64010863706fa0d740dd818b06e60ddc8ea87bf08e9052e07d83d507b2008431b809506fa0d742e593270b4e059c3e9814b089a4b3a07dcde102ee264204acde102ee26446f085cb0c0e0f642dc8633003e18b400c8217130a24a43d98979122a03ec1488723012a155c49594d10a5614bc5aa4095812a1ac46e9492b9e2e381474a870505fe2c8a48ac821160d085e6f0898507aa18b400c816b12521ecc90c8217073a0d94091483788fe0044010801f003227a499089f08c0f05dc2e192ad252e264225dd2ad132105de0bb84bb0b862454303883713a224ac4de48378c0e245425d85f912524adc5314607906e47243034915897605dc48a85c3252e259248ac4bb122a17e449494f11309245641b8607033a2de225dc4bb02ee273441b8607196e382a41bc4bb02ee0f6441b89cd0bfa157c0cf92b71be522a62fb95b28c0f16e425d89eb02ee26d459689ef0032007c00880210bf224a44ed8413089e0f64319862d0e32111c38290b0897716e425d88a90c0e11fc48a89f3264227a48d688f525ba25644f7895b883221324acc0110042007c00c8817273a325c4ed4915882e16e425d88a90c0e4e6ca09852f0ed617cc38746078fba17d43038417033a4be2303c0110042007c00c860711ea4b749ce8cb713b5181e2fa94ed0c0e27942948d0d12d922a625d81770b7226d445485f512b253b448a860692b3067420b88f50202070c07389b8915305dc25d89b5082e22a49cd4915938e14a42978cfd139d12ee1ec86330c6e12ec1ec86330c6e336c0bb85b908fe4c8441b89cb0fc61064454942d11ea4b74a7789b8915316e4297876b139d20de2fe844f07b224a448a476b8b7214ac2948da319fa2a72387c47f15564c8455c439988fe4c844d6813b1b46244a0bbc5b902ee1dac20c87dd07321c3c0ad819d19724d1c521470f8fba10644f585b50e1e4f4a1ccc55f02ee1fc41ec85f90b7237cc0cb876b080618cc31688371152476438c839913dd22a6afb870523b215dc55548378bee170c94b91d912da32644d6476b8c6e0f64319817709771fc466d417787b218cc31b81770976336c4f944bb88321f8c0bb85b908fe4c8425d89e9256e27ac8d6870f91ea4b74a7789d6897711fc99084190fc616e495b8aa70976255448094ef273a2134387876b14c22a5c2e389788ed711fc99091ad13ce1822387c47f26424adc55385b90e1e14ac304470fa56e290a25dc8370b7211fc99084190fc622a450384bb152646b447a92dd29de28ea25dc47f264216e495b8aa72bf210643f184770a56182447a88f925ba4e9440894ef101e21348e186fb0e1e1c2c3d2895b12b2291c40b84bb00e627f44be83c1066e1ab4a0187fd0ed512ee24d852b0975256e20c87e308fe4c8495b8aa70a56182447a92dd101e1e94408870b0e1e470c426939d11f24e9424d847713ee256c40b8a01097719d40c184bb0c8a0ea47ab4a0188fe01cc50086ad2176431a503c8cb256e269caf68a2d219a290a4e4c15f27fe4e72454c8a9106e232c23f9321256e2a9c20c83d90c6e00842e3897906ba2724530815f074a124c22e8461030657c4099840104521e641bc8a2d03e628224e4c47f2642)) (q (ReplayFast.packedGroup 6 0xdf4002832d065e0c9c1498399042a413c03c8187203e0624732903b0036193401981ef1ff106261678de4830f38c41b2836929b6061c0c4903b2166188c3bd85a90c9a07ac3f984c310e642b441c892080f3062c7a0836506d2536c028903b2166188c31580790fe612b432c86b30e4e42b210ad539042a062c31594da87330df48438381209e21ac48e90ad07321c9c63849eb96f61c1c5c24361a3e228220e9c139064e0df40f48a0908d25254846837d1c72059c0e98473209e0e0484381e506ba18dc4f541e986c207a471c838494130cb41938abd13f70c9c19689fb255a2bea4fdc32d064e2bb41978afd0b6a583456a89fb027617cc21c87072b8618124fdc155282927ae2348a3a90db0dcc73281b5002a39b21edc62b24490e661cc83db14120f7482c477fa4ce54921c2c385189e10ac6284385885e10d462c413988ca11ac19383b3027242d40f4d51513d6313a09cc3b308ca11ac1938293089e429c85a838513f6313c09c842b03d10e162358465064e0cb41d98aef086a42d21b0cb7b086a2df20f4d055070a42241b0835f204e410c019886d03d10d6e1ad877e947b1bdcab648798c9221e251dc16716a2493240ac51f0a421bec06f954310290f461e894c5031510ce22f842991862324145d2dd263a242a0d6c28d28360a2c0d685f0884f37ec2148a3b084e10cc60a4a3bab02302251ac19f171e4d4472f4a338b321b0c94440318c9600c4243474f8e9e1d4c26b4a2f884610945fe48458cc20b446ed84f3145d030641f8845018128be168885323f6096c26b4a218c8e08f48d2427b853e0a8c72c40a5814a088c14f827a8f1f1e3c3bf4a0987b64212503c20f073d28060ef866710a64e6431e49fd80e64f324fbc18f23ae062a4f9c81f280527c63f1841908ba4b1494e88c88e6f33543828cca8e631cc439587371e291cc679187311e2127be1e686a893d710dc5ea49e985663bba4f3c381166113162f2855d10a6131427f455f83c615842af86c10cc218f24f2c8af10f5277e35d865d0ffe1be24eec5e9036d275e2cb858d09aa13d426b49cf817a273a4e8c5e903690bb6176950e939f17a40dc440b80a2102a43ace1102f636aa299c58d1dfd102e111802b02f6102c81043f9890e0fe4299407590ea01d24e6c2971fbd272e4e589cd1f6e0a947e449cd85760a9c89649cb9f9a44d4151916e8a37147c059851a938f187c310871a9387006400f80f88a3717ec2cb851b0be1270605a80f8937b11843ef88108037005400d80f886431c6c93a926080f300ac0f4832100f109ee35c82f90646483c13d43ef87e20fba4dccae9136b10946d7497dab52254a4aec97d1bfa25724cfc09508fe4caa4aec97d0c5a18cc04a848309021c6c29d851e843707cc10d49599bce02524a3c425261d10a66fd8428927b105c9cd4213902e084a495c2ad1f4d24a64108db6828b052c0a2401d803e007238cc01f0e312456165922291d704148da469589061a521c5c175071523066ee809491330b3c5ff483785aa365a406cdf501291c2e6d0809481c31c2c07047f7a4c6484a3bcc3b52a4d1d060058f728e772f4c9ad40718b6201c2391c5b51181007600e91188e330074a044695ab2e02522dcc5b3258512ee2da938487170214738431f8e8245b4a1642e7885a4aaa119c19d0bea100ca94422b888a15342264227a84e089c115902e844f08a41138694845708cc82542178e522cc20e8c1d120a60b9c82241d185da0b8483441c3a15e42c439490aa8353108c3fb417781ce10840e14159887232e2088c7110846204a04ac1110b864a5c04a81a912d9025604a811102b223644c84159a55a044204ac425022205dc3bc8159012a16e40e88989195226cc3ed8cb912f9074646c811082ef04442e18177252e26120bbc163089e06a404a801f02ee28d422581a523e226e41d2838b068e25f4752946e82ef16e4073844f003218b400f81a9020616e43198723089620da088c1110c6618b418f8719042e05dc0d489eb0b72007c00c8a430206039c115411182ee07443ed8111150e06a44f5809514ee16e421d8a4327b6298218fc21702ee0444543809514ee07443ed81a913d616e418f84110876290c53080e702c61eac65d8814863f05dc0888a8710423d744d3422b8872405a10bc1770b721c4452141d182ee04445438177156e206c04a937914ed04460bb81a913d6025453b85b90c66007c3168019042e044455b81d11b51044621287db022224a418f89cc842f27ac5308163084a334455b87db042d074652181030e4608aa0d4c1770e76269c0d4873b256e170c4bc80950b7226244c289b303a247644d641d19c9a2544493870527ce182c4ba8529278906a639d84bb02ee2a1c0bb809514ee10f40d4873b003e006407e81d08e7705dc04a88d9113229da345d33309251a2638884232a8e53ba289d4eb28b623d220dc41b262105de0bb897d02ee11fc39d89b3264204ec345896d0a2616e4073880d13224b5434493b6901b05dc345896d0b7211fc39d89b32642574c09d473b82ee1a2c4b685b92b5625f2345c51302ee120c2af8da513661a2c4b285b527a623d496e92c9130a4f7c21a897c8d1726cc2fe847f1c7224a44c889850f56107c2bc85ad1b3a04ea2e6c7ab1255144e0bb8095131111de38287ab101905de6fe87bd012a) (q (ReplayFast.packedGroup 6 0x355e15590389a833f4c87d829f22752a5e8508a972071348614983409a1b00e476b4d0b8452436267ec7051a15339621a93de99bb10e444d87112851336e8848fe1053e451a66bc437263d334650b8b1899932bcc0398b42997f11ac85345d38b6e1eac2e94cbba5ba507c58c4cb99c9e2c622e9c7050936174a237c32f104211ba65bc32f1c0d32a65f1831517e5281e3db8a0699330d4c53b4c978a8a27ba5ffd387069107260fa81c886df11cc1b74bb1883e523a51dd5eb0fbe2ffa510c42308322c5a4cdc4df192e4d9a119c4170465235621b88d48cdf19bc4cd49ef8a3e38aa4efc79b13dd085640b82148fd700ac510435b8fd60d6a3c7c7af0f1d1c663a389de81cb004c38c40e181ca0382093d507024d1a0e34195bc8b430f345d840b18b4202c2059c5ed01651c56218945485071c541418a3a992f17ec3db95449397120424189ca990f105c0e04c7982ea08341ce4bff884650425eac31d075231125e9c42315b12e1e04a85450a3d2a1e54395dc970b1efc8e248ab883e22aa5bdc8171d7d17168e885c496db1ec494491d1197d2d4699b87ed23a24a24aa244638752118a596c7b307721f4a549c6ad079a2a4c3e94b078a42025255cd2150df12ade38f907e956b0ed477b4aad853656ca49dc93b06e92aae14182810c7a008c3db8614954f108418692be909f10944274aa5884610645fc4aa386222e6a550c423084a300254fc41f084a303a54ec423083e2c5254bc2b91f2d2a4e3d8821b8656086a50ec3a926d90446211871102222874a774a8785e6516a340c68107392a1620c952c83f307e41bd492f874a24ba540c529284129e628184ff091e4d3a53bc1f310e224ee9b183728d0316a4340893a94e7165c7574a71a5ba393c59242f185e246b2341c1e103be099a0d5c88102d60d4c0d5839d0046550414086830daa0ffa537c175197a2204a3448e591ca15b2533c20f04d112ae32a84aa926b1c1c21187db1269298e38384231269298637a951688b30c5c22c4a5d830e41724fdc52d13f5296629b93ce83d7321c0f54a4f862a0c745ea445987461162523c3151629290e6ac8d631ab235446ac852d1aad28fe0d380f7004528ee27286cc84371ab410d419382d2064a504d2a3283d1c7631786350e39280e2f58802902b0f2470443bb833a1f8c218881484ab05ac1dd85cb22421ecc90c881b29f61f441b482549297106420187888e170ee43d9870b102e4c5c46987990b2a39d44a549fb81ce4a12374c6dd0dd127de32d86650fa527ae86889cd91fe19624e5c5270129268631e86f525191ade35b87ce9297205c4a587ce925f107c2da845d120a587a490c81b2681247621c87071b7124162e795228f131f6c2fa85b5254a4f4c2bc88f511ee1e943d492dd25622044ad986490d6a1e22455d28f074a4eb2439c8bf047521beaf791e48ba74e542e993968faf077c0f094bd120a25ba153cfe323260a9c8a5436f86de1f5c491417d8b6a05f23bdc0f30a8a148c49185ed2bd11d1604a85fb28711cbe397877b053a1d123bdc77b220520e61e28836906316442c986848eff1fa41ff41ef83de45ccabd8fce83df07bc8a582af1f8d1dee397829721e11d168a0829522d51c0e38187338e660a7415490568e6740cc14b90308e0740e435cd05d052a41ca32ccee90cb2496c8b94659a8ee0a5c87c451f8902120c28f80948c9b20c43268659052e0ac48734659a1ea0a9486d464d9062521415b8e928c2f02bc66195fb100913363f495ee898702bc147443f8a3e47cca0d852087630f249bf43aba8da07f21ccc28d016e06da1b0c9172bde2012166c2cd21f644ec14a9162859b0b3489582a921b90b3614e829721d900de35c8036842b1e64a2f41ef85320a5c7f141e983d23aa46e682a31d1907a60f48e91055e37220f4c299052e375a0e9c9cb03a607a414c89cc83d3074c8a282af1f85074e15882b305363eea0e7c5cb0d8a1e54aca94e28387000c849418fa5121f420c4c00320cd061e1448e47016e07320b2ccb108622fba09cc6bb0e8a4962096d0c3217212c485f40798702421a029c1a507f900fe0c781651cc9006e09c801b08e20cb4193803f08762bc4193832d0272006c238803f087e014c56a8a0915f64cfc3819412807f00fc029c01b29fa282201fc0530272006c2388411065a0cbc193896f12e22bf45048aef15f61eaca298953263a46b401f813a80a70cb41938aec806742440bd8f44803727ec23481390526113c00d82d105a600cc846903b1f32540c43788af076100ce2348139064e07a402980331c8a01e2019c4690272498c193877f025a28ea00dc327003607a40198052825b25742178a0280f305ac0e7405396f610bc21c8b7f25922db2019c4691341006e00d8469065a0cbc1938aef006626845c24033864e0cbc19684690036113c09c908d075622ac57790af1c62426401985290e66070c856871f138e19cc3df86b31036171c3dd90b327821fcc0b58b8680670a4c57790ab00a642c428c8ff9157a00cc82782cd2241014e4f58727215a448426685cb0f7624ba019d2170c2e014c104905f0cd249d200dc469064e0df40f490af03a60d8400d8b6d23922dfa00dc361027211a4193837d03d24234196832f003642c41b783db209e0e04843835d29b60054007812d13ed006e09c908d2132) (ReplayFast.packedGroup 6 0xcbc10d86ad03e630044458741001e3dd400992cb126e561a094cb211346269c0af86971e0a229c5a992910a7a04a2139c1a11cc907fe04c8ae501323dec21b89c301ba1f6c3d5857702be0f244d18b2116ce04ec50b8f730bee16c44a6894f15f622cc34c92b1114a0c9c0f98f1312760b5c36786f50dca0d1c13987f525120e3c1f4878103fe2cf41ad93b282532c840948b5a9ef702644cecacf134e268c9714099ac1a267404c8ae8933b0264b06899d12d93dbe0999436933b16d44ce496d957625a44b692e2933b3d9ca4d40998aee04ec2f985ad1ede00562bb92e10275003e00a800f0132267200dc3c9003611d26cbcd970ee53dd668682d69df3021477c41938102064a7b3cf6715b210d47bd4f5186f604ac1ba4c018f62171cadd4437886a10dc6004ce99ea233a27b3c4371ef53d6e82a90430442425a06bc0d7028e06ea759c54b0115342e2908523094a49d211aceb31641087e10f8f75046a342a10fcf751eb6087c7b34f759eea08d487c4f7d8b6215b2759c31316cd12ee75984ba9ef72c5421c8ada9eef058c21b933b26a53dce34b843528ca4f7a7b7d4411665270e4e188c09ed316d40ad883b258d3d862da815b2b724b1a58ec36526591ade3cc83b11c360f241bd8b1304b62c7229ec53d0d6d3d7e48e8c8c9e3b0d4c21d83b324124c2478e893a84f3007c13c4f5d807a00ec1bd46b7904250cc35586b69eab07940ef893a8c5b18b4319871b0a3d3d4e0f2938a9ea31eec9dd4f478c0214c434695109e1720747854e0da12e42241c090549b4b0744994488586e2221230bc6590c2e4342220c44125e532fe65f90729b4736946d14de780863832320c6411bcd37260ba953285071fb414143b190360ec2082c1051b911f9606994908f1f1f943c74aab83c62aaa5a8c5fb16a12db62cc8b6c90db23344364a0188fe280253cd5b514f100fe94a803e8a37146c29141cf902e073a519c59f14653d061ad882b0fa53cd61e4846c9dff039c77f4893800642ba20ac2750fc610541868707283e25344a888b3112614441838197280132763f193bf033a217c4598510928f10944a3491382b6244a364c6c90be1142e21887db0bee058c3d585590a163272791c6b51ead24fead9828b927e0a2c4a24bfb88322fea78bc30d08653c560a893488bbb1c449a694ee8a17058c2ac819d0b5e126c2c585dd10c2142cb00473d8da60c3c39e49479186251c08092dd0ba2173c94d418782e6061c0014edd879a1e6ca114e7d8aee04ea670c5ad1cf924c62fa8930897f01cc298868d097d0b9e1738ce0863f14bc384831e885b067421647918f221ed2498d303295123a62ac85f711d110b6216893085cf06741738edc9e23000c86443a7874e2ca2782c3a700e61a5ca1f81829e071ecc0b583c307393bfe4fd937b28313bde9ce8b309d5b39d47568e029dd3204440987db0fc61eac6914ed38fc60f9a552c0a9241906ce2128aa48017067c00580190365002e0cf81b30026002c00b80571c0d026e125809a97f710c45fd48c58da60c6ca9581c10ba223126d2c4251b4928fe0b98e75147e0732763c6290c561fba75fc71120fd321e0ad8c8697f710bc5fd4ebb8f564df47264aad955a0f9a472c5f711c93aa61868ac097d32fa43054e998bee56c274ac0031e8d00de02780369d232bb43838afc963b0b4419f4b1b96422c8c58d852f23822c72715ce2b1d213a4e35d926a829b56340a6418f8d66171c0c74b078d820b2c33083aa81472c1c79a402b814600aa3cac1052c11063e3ca818e9d2346347be84b523092c1e7b4829f1ea9120e2408483160d3a163608e85122d3a361b595d88027004ca2b42ab9cb23a9c1558dd49d0b1fa40d641918b36064213dce1f04f63752738d1051fba0a7c8a14e6da20244fc14f8fd690d755447cb484981964af49ec42b985723f8a04dc09b2a811726032886a80cf0b2445f40658cf254bc0338064813700f402d88490b92026a733cb230e222d72146c293051939862d3955690a312d442885649ca745048c78fda80bb016402e4e4580a257f2520c5bd0b8e214a032c065148138e632d87ce9c670e04763487590ea3b42239c4730ec24cba150d13b22f60a8487d4acd9c16497a284cacd0a124472566ce3304462b3487d4e339eaa08847bb4e31837203942f481949c5738ac8c384b71ef538ae25884b31efd388689f9101054245fa708c2b91fad027e04f94a69c1b22f40fe83c9285d37ee3338dfa9c1717f49fd4e07971e1322702c3f50efa0d72686cd0d04e1212601e88489c0732f41ce4b6582d22d9469c4dfd8086012c2804dfb809615dc24b49cf939e37526fac09b013a172c5b24df3a07237c615690a09bd7078c8e895fa90ff1aec3a582c7122e06b43f489c70df11fae2b2802d29e50b1616294448e93000424340c1804e028c06095fe805700ac3a487ea8cdf0bb443f866e9bcf1c9c6f54ddf8cc20b446ed4ddd808e06ea6e9c38324d91dc6a6f8c208c8f1f6c3b841eb8c8e07aa6e6c5c71dad372601c8f04868b0a4c1a24dc1ac0e464267ec70719f936c656f8b1901ce2d126d7c5771ab9321e0ce8c869b53502ca0f40b98d8202e493482909b4b106456e4da395be10c459a4cc999922b1a6cecd9d1846368620c8c1c9b3b10942188d489b2f067493746c98d921fba6acc0032141)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c9f28b1125922c0c2e993ed16151fbe46c80f0801703c400581b5033e0f6a005c73701e2002c1edc8d915ad002e07888d9167603c40cf81b702661e34256844f10b21fc42fc800b12e62afc2db897502aa170c8ec81650c16537458888e50e0e0c543c091711d4e3dc41ed89c70d8628cc27593a10c6e1fba39bc0f1110a1cdc59d488590b2100c0a481b525e206945f34737884603c4a84844f02924bfc97881bb08964764a6e8ca922d11c2e61e8be68d6f47ac8d5817302de482a078cb0f01e231945f840f1961e1adc3de8cb301e20c0438591c9194903c635b8b0f145228b42a0879917e203c439b80c28d6f378458746778786172c0b581490aee34e40b286710f021e6498383008ce30dec3a68b2c824f10f409392f081e3113c0de8671060203c435b8cb281e310945cb8a29145a36ec8e488c3194a55fc66c80f10ced1ade5cb879926f246fc40b8cd90d6e0e946528897296921ae0e583a90d6d19c60618bf1172e289c51587db0ce208744358ca511560154439c57702c921ae3858bf08ce32fc40618b97039619c43858ca48ce30ea43ed815b11aa4bf44558855045215dc0c185b102c901563ed85b10ab20e9446a8ebb18862de472a80550ce204d409b819b244240fa38ac403190d0ef63ed84250bee15640ce871527f2100c6cb95f711662a9476940f1833a1f8c66b8ca5077a030c5cb93bf10ce25545148a2d0e160c04abf8cd912b63334587816f23d60074078470b972e0ef4061870b080632cc3de8b0e8e170ee40b787db0fe2030c0ad8a29145a429c84588270752072c59d8159161e33348f583370a8a03b407880c502390ef65cb870b19660ef466c8da916751cde40d933d0a390ef61de8e09161d1c2e2bb83bd172e05942d8843b281e11c418088210bee336459d8a17129a1b8e34c8f1c8d6f26d459d4697894a474a33bc1cb1d360ea42304637879a3d0230ac6fb2acd14ae2da949b02be0e9449795f1273a11840c1840d11720bb2237d59911be30ea0b2c16508de04ea0b2c16517de319409d416582ca328c8db8b95239247c465841658a560c040b294b50b671e6429ec897237d14ae2d98b9502ca14f406183bd0a5604ea29ec5b3172a16d49e988f525ba05943d98a2514465774a2d80df0df60d4c0b783b90a7a072c63c8c93142e56ac66a813b1996151419b93c313de022408d453d9202232c1d4853c8b6705943d985cb02d60f0c1a981491ffe0e749ab83730f36092c39a453da6da324a0b2c7b302ca0f0c29e94e30b661e6418045b39c1e32c229ec165078605ac658853d1c1e0c0229ec81b102e030c66a893d0a6204ec6268cc482cb32c43f181bd02ca2e549cf95a31b760c044a988f510221bec29e881719aa1cdc2dc954d198914f65ca85b51b7623d430485290df6289451187990e160ee498b9389267a280c40487370b22556c0a6452b8ec22fbc21d8ee119263354ad3846f91b2334a21bc49b0a5616cc0ad93b929d5102630382970562457a1f4c0dd2af90ec6b0b83b122260a9487543b1853a0adc8af40c7818e47fa1a8c351056e0ad47ce43519f1a0aec820432f89c213fa196c30f0e0e09d4a0f842f269909462358251064f0c9c15482b720f90c9e81982b120810bfe15d9178825b000c09642f3854644ba169cf931f2e0aa47c642519be632fa120c3f32b1d08d61b38b1c843721cc32641ffaaa25334435418f889a37e20bac0d127c606da0a5c36918f1003e2fa87db05161fd2002c00f2bda003ca4e81430aee47ac0ba832d079211b40688f21029606dc4cf8e8b0bd217b42f780232a9e125c95c86e525121b940028f21089a090405c8791197a0d9430a89a08297052c75941759d4a003a094c809267a0b4c0db40998bce178433b93a880cb14a4a46401b846a2bea007c01b001e0f2440d8471087a248423a83271e161e6470d86b707623d4c44286f30dc641d43158637031d006e007881b07923c2c23a8099064e006c7258e491c361adc1d888850de601947ad40998792003c40d8471284a1132007d2ad001d020e38f900c801f020c007876115d20f2465b8083001e1d8457281290106003c3b085b515ce2b6404c8add12fa507a094c083001e1d844b6408381062da40418b210252026459e940b0fb6285cacc8b6727ba2d6a094c99d0107020c9f38b41282617cc73e4099801e0f2421d92630131020e2fa8577027616b41e48083258e23dc34c8f55013223d496e9413162e285cad58b3f27ba2ce204cc00f02de1d841e4843b034a11bc95a930913860262041c5770276003c3d987610792020c0948cb71d1e37dc56889c315822b14a0f8953263a1804a168ac90a5e4f842e38acb1d1617a476d4129801e020c0b7843b1212069495a930912ca02660ba94c904a1020eaed8960801f4ab4b06800f1666003c597800f07920a4c227808301322cc4197882108de11342da84110af21e941ec85f50c0a23d496e87db1022040456d8b15268e564c179819905fe45cc89c83eb22c210241a840998bea16d430288f525ba1f6c04c40d7826e04d4004409995b62bac58a40838fb617d404c8b311386020a04cc3c9196d020e1e48adb15862c544c080d715d6254c98e86011656020c8e693e0801f02645b4960d1ef602640ff83c9065e15dc0bc800f15ca04ec57d85b10251003e1e4846f1042) (ReplayFast.packedGroup 6 0x21c061860511ea510447886fb034a075c3ed8301119a52d409989390f0246fc4fa8817112e1f64aee80df166257549258ca083af076c04380c3084a002c2d685f30c0a23d496e880f03ae0eec3d287a925ee06640cd88cd001617cc2d6808701865104506860511f24ccc47b869911ea57744788133029215ac5c5864f02ba3d8401680e1001249fc425870d01d1076e1dd8781010e030c212800b0b5a17cc30288f525ba203c3d181a511e21becaee80df139623dc34c83b906a63d541ba81d903b60fc4a0d853307720d4c1ba81a513ee2e6463c8637050e397a0edc00b010e030c47886fb0b5a17cc30288f52bba037c4e5842525ba203c3d183bb0f020ee41a988f70d320dd47aa81a5037a1b642f581b703b62cb44fb95b71179076e04380c3001616b42f9860511ea577406f88f10df61644293851d05f507662299309129248220ebc00b0b5a17cc04380c32882075c0ec81db03ba282c1dc83532106412481a9059210a115c4a4906e8777002c1d9c5ad0be618140d288f70d324b4ca3d43398d6a192c23c85ad24fe0384476804f01c6247c38987290e4e12f4477431f8b5a17cc3028901119623e499988f525ba311c20f87ab0a56204a189c3a90b5a17cc3028901119623d4623841f02be57c42308229279907260058087018617cca0985ad0c0a274c4ea84191202232c0e583a913e211842018e9b060255fc5f94165801616b42f9860511f24ccc04380c3127206043c083a9067103c6043844101e22fb44e989d506a605bc00585ad0be6181447b869911ea4b740618be30846059437d870717e6151418991c301220ee40e581c912750c4e10c81a50fb21f6c36c83012836369c2cb843e82cb021c061844117c6108c4e989d5034a002c2d685f30c0a23d496e881110261f643ed87a30b121b64180809128361e640e58533237e1b8431b40f1810e110400585ad0be6181447a92dd11b6030c3448be281230ea44fe4087801616b42f98165010e024418980f1195a3c744848699109a2e42189c0871d96021c1d98091001617cc3d99433062604cc761831f146249dca18431f810e024400585ad0be60c7ca0992c72b4e23dc34c8f1d19190c7e18981330376034c55f4313801656b404387b30b8e0ecca198091001617cc8ed944b1ea61f4c0e586870d4e1a7c5cc83572862024400585f3077626dc31e8abf23d62e24189831f0a9614742708b93293e47321ddc00b2826569c6464091810e1d840488ad68673476c0e5409182ca021c3b08beb012225344a98699263a0eec005942d0b5a17cc297838917d90246043876102ca2fac0488339077751845f943398ec2507c3de8be681235794043c0870f7a024400585ad0be651041dd833911ea4b740488087284a507418043bb810e0eec180812792b2049a1ddc091067223d496e8ce516010ce68d6800a81232c0c3de8087810e13941e3800b0b5a17cc2ac87ab0122205465a939d0856254ca1584e70a0d02460b2800b0b5a17cc1dd860311ea4b749ce8cb5195a0ce42aa80908777059400585f30ab214a440a8cc7196a333c9ce849f129a0eec283cc6517e50eee3f187ab077502460058a15142232b465793cb17ce46dc5c680d30121139658284e5078d139e9488163033a071c283882e8777058c0ce92bb07751396178800a878f002c64d91ad0fc6059464f88f525ba322c21794ef1022328437d954c810f021c5818087078e31945f243c7801617cc2724087810e2c140b28cad001631945f391b71d922e32043c7ab02ca002c2d685f3273a10ac4a6895328561a6498e92910a5214bc2738c65078e025450f8bed01a6147496396010342068c5c980df010e0462273d39d12a64a444b9897516162c248e080df2c022fd456b43c7801616b42f9838981a606eca9f932a82cb0e241e3800b0be6059430088f525ba2c047278b0287130e2400585ad0be6059430086e311ed0e263b0800b0be6059430088f507122f8c0b2800b0be6180447a87610712504c6464389a5ba507c38383891b722f9a1e3c00b0be6059430088f525ba0f1c18084e70ec21ef42b98a17283e2f9a2b9c761001617cc646941317c5139e1e38301001617cc0b2860111ea4b7446d84e70ae617349a98be28b9b002c2f9860111ea4b746458573942e393c5f244e789ce507c72787bd1935139e0058c8b0a9a1734af18fae878f0594589800b0be60c2419981cb1e8e56fc38387050d9e1f946484165895a05941e384e7104224a404e8abf27423d2a273c81502c91396a1a800a878f37844ba8973095a05246f28865078e39fc73d803927b206d404085e31be905960b2857317e5059600585f3282632d43de8b1081e3504c005c0f100164ab4061400b81e2236407881650016542455f400b81e2002c8ec88590f1a2c4459d81a912a223744fd84e482cb03c4005815b02ca2cec42c87db02b2139629b8b0a82cb03c48ec8b110eea03c400591d9162225d44b9815b0b86109442c87db27f222ac5828b03034a1ecc27283c10aee05bc1a989df02ca31e459d85f70b6224740d4815911c2254c585893b252207d40e2802301be139c68586970a411396078800b23b221ac58843db8a46149427285a3094a4c3431b4363a382553406f86fb06c6564a005c0f10e6e002c1ed87ef2506170c55f80f123b214a442c87ef0f1a)) (q (ReplayFast.packedGroup 6 0x187e00891d28c2300448d94607802246c2301c0110c79008e00880228ba720dca3a45cd8c4e534a11ccf4f219e08b486e4221856e08e47bc82211ec908e611c8223223d08f611e90368b93140408984fa8437001410d800a8b730014653800a8b0312b435945739ad235b46b8852d1af514f606580d90a7300445c790fe8a5716643e845278b1e167c3e8451f945e1dc2283c2cf23f5139e00284e5001512f687482b51f890ae615c910b1f660aec88942b9897a0ae48c944bd856e12f2272d0a7097f410c14e906c897b0ad47f6435186a22a5a129c2530b91127600288be89073c4400544818f66111223fd3e7001511662fa88c50636160495f4441abda002a083d4ad020e044c5f4443f83c6077c790948100150b6616c864d001510f63f48be088573a2c00544098d16253a1c6c0d100150e26463933311864b7408093b126864e121c3c5b508362414455434d8c3e52ea06bd1a911ea066c08080d72a250ce600881e328a10bae40d87c685cb1004b0e845885bb0ad487240f9a93a002a04ac5b502b610741d28ee30305007e40e8db48023267c00f8011012a58444d3401f8022007c07c80950b6a0b743ed899127a623d496e895d0846204437d85390a3d0b76008809508fe518c4d942798802008632b800a8023004400fc2eb12c9004600885c327da025200cc4b11f09004600889a71cfa03e44c891ad1202232c4d6801f0032261200fc979138500462e38995135a03e44c889a70b72240446588f926664e9447b86990a6216f409d85f30b56004423f80dd147a26cc0dd813314362d6425f898512e20f0464c8989220e257200cc3a526162572008c57701f2002c17586330c4a09e437c8959002213dc50c899105ba269a008c6330c4a09e437c801f12b2002c1728011003200846de89c32bf21fec0f742dd86720b72172c0f906810b7609d8965131217cc2d8841908024afa13cc0f9001609e44ac82dd132210044c442dd80220064010801f12b236f46ac800a84f303e413c880d069a002a16dc2b721f103e616e80f905b61c3a07cc0f9000a004431294b505ca22640fe83c9070e4d2c8d7843d25e24b9c1b4920285cb001416d80f9296a18cc31282e50df206943a2800b003e0e24a388ca6871303e400294b5067e0b9604a847f090246f43a5955a81f303e4002800b0022008400f801905ca36f4a3a42e585ba10f479a40f985b6001404a85fb0c66007c31280190df2208417280f9033e528437f42db88fe025416d94631c3613dc3164387866a270a16dc81b1c39074e0e982db00150d3e3cc8642869b209c7884339935a0c6c4c843018812181c89c82a522f10bee1e781490f320dda175cc3d05b90b9604a88c10a72120a16ec095138614e434a41d789ee18420e5c2dd01f6002a0e4c1c917f2109467641c98872108c60a4165890a15ac2b481330f0206d40dd84f9274d02fe17280bf243e0d32079c0d30a96535c7b781ba81e31e6c4fb837a81d3034c95c40e191fa4f4a06bc04f026a00a4623855902be035c41a884b114203a417580e1071903a643e804f188e03a407988e7071a127407840f3914221f43d387ad069e0e1c078c229040d03861c387a7069d030e2aa959a8017002c43940878f2e4c840cf85fd0aba46fc3f4889c801703cc07092c9010e030c00580f1063e319458140f181c207246328abe81c303cc97d80870186002c0e480e116de46b447a92dd03960c043ed80f3063e2f941dc85ad11ee1a642f983531276076420891c302ca2fac0788ad6839703840058087018607245b7831f17ca03cc46694b5026624e43c0853c839347c4079c0e1010e030c00585ad0be6181447a88f725ba4ac4079939d039230f433b8be4839303cc0eb80870186106400585ad0be6181447a92dd0fc6204437d81cb0391075e0eb800b0b5a17cc30288f525ba3194588941f1601076e41390a683af021c061800b0b5a17cc30288f525ba23dc34c80e113aa07245f9895b17da0e2456b41cb970e25d20e4c00b0b5a17cc30288f525ba4e7448088cb11ee1a6404380c303ae072c0e481db26da0e841d48f55157e1adc5c541c9801616b42f9860511ea4b749ce80e116de07245f241db801616b42f9860511ea4b7404380c308321f8c8e188f92666067c5c483a925d9075e39280870186106400585ad0be6181447a92dd0fc6203c3d488111202232c47b92b1043a2dec356830108064c1c22f87f9213e1e14348890f11e6385a079c00b0b5a17cc30288f525ba236c070808701862f9c0cf81d7171a0c7c64d8173039a323406f8111195e03cc58241d78e16038604380c3001616b42f988f128261bec302944111ea577406f89cb03ae326c50881db2afe076c04380c3084a002c2d685f30c0a23d496e82fb101e1e943d4858525ee06640cd941303ae284c50794411936577406f88f9274a23dc958869911e21bec1808df7171a10ac9ae8caf01c21e142b483390fe910ae00585ad0be6021c061860511ea4b7421282fb2386504ca2081d7193623e49998071026e059465641db801616b42f9860511ea504c0eb81da878f04cc7b0815d12720eeeacf856a85f7002c04380c30be6504c2d6944103ae326c50888f10df6181447a95dd01be272c21287db0cfe0c045c685cb24320f0c09989390f02228c0edcf5f1969075e00585ad0be6) (ReplayFast.packedGroup 6 0x35606a800a92e74354005497185263b124b6c293264922fe14988be86430c84005471985261c624b2c29329fd0c66149831892bb0a4c79449598526478249bc2931bb51a3e149868e8ddb1bb4005492185262d8244ac8950015247e14995fa922f0a4caf74909a7ba002a47ec293283523ce1498cc091df52fc00548e9aab2002a470cf250015237e149891691ab3a9400548c19d12002a45ece8f001521c6438800a860b0a4c182474d85261d3245cc2931179093e149824e916b539c00548a7852647ca3f2c2931c8d1be614991b88def477400546f5852647ea379c29313f11bbe8f3800a8dcb0a4c8b346078c0e002a36fc6e500150b5616a800a85a30b4400542c98592002a167c2cf0015037606e800a85970b2c00542c38586002a163c2c700150a16142800a8193032400541f383e6002a0fec29303f90cee149833a867b0a4c19e433f85260cfa144c2930511185636f800a86630cc4005432b8656002a285c6ef00150a3e149828e85bf0b7c00544dd8dea002a216c6f3001507ee0fd800a85af0b5c005440985261be20cac29303290ca6194800a85030a0400543bd94ee002a1a0d3c9001508a637b800a81fb0d0406888d901f9071e0f281df02920f3c1b940fd9352229c07e405582b61f6c2d883a525fa2354455805510aa08a207ec0fd26362dac3ed857702762b445a59283119a0ef459892c915ce056c29b81c6877b04cc56885b10812393207ec9a916962cfc3f192b716d6100c07e8b31114e587c56840fd81fa4bfc56840fd96961ecc95b8b6b080626a42e185f9077215dc0b7813b077a2b9c97894ad033e05cc020880d0e3e132473380ab01fa018c7798800877b17dc20187e308320674989928b190e217c1d488b325622ab41de4341a55a03420e3cb5d02b22c8a068cb670f7a358c6898b6701a20d0426e8c37086206744348d950fb6142c5e8815b000a002c21688b511664a444a681c72b32204406f86151b1d142e6f08b6686832d9c0688005001621a46ca8341080a1ef46b1434198ca30dc6f08bd110d2365445c86cf0fca1ef40698d8f1ac6535c2458d890b6e142c1a048b998ca30dc4348d9526a6253495885772b6617dc6c840db81b61e6443bc657100521a6068881b01a221a46b180050016344c1b094c690d3509406843418aee3642068c3411af621dc5e888b9186e10940688d630fc64c4c0ce885f116615dc6c888691b2a4fe420188e92bee3a741f380a907524832434c87717a235ec0688d63117230dc989886712aa3bdc6bd887717a20d04005886907523214a9e8b6690d335ec45c8c37084a21dc5e880d11ac60ee43cc8341001615dc6c885b1033a056c74b91bb0266435492440d18682002c1a7887717a222e461b815b1af62abc5598d950fb6034459883a511aa22ac77893330aee36442d88055045308a40c140d196ce0d4c6ca87db104e21dc5e888b9186e056c6bd834100160344ac19549026636442d885f7245e1e0494f886907521b3ca7c8c8491732d9c0cf834105c70b8c00548778682002c44a8b6690df107ca4c43419af60d046ca840703b50d061a081a51af60a4c9278ab10fd208644378b311c820d4c36c941b23ca14cc2cd85990f320ee4596839d0cf21aca437cab110de30dc2a08b6690df1fa40d28d7b037a1e6436c91bf10ee23fcae88bd0868335ec149924f1a262ac46b18275080222e461b85fd033e15041a08ea710de44b245ccd7b1ac61004149924f1562321c5e88b6700f737941e7807a87d30fa4005418f9172052446683d50316001490c8e7b0b9606f401f80f11bb6063a45ccc3d11711fde06c87f69173378457345119bee30f46018b310f5647c460e87e3288e253445992d1032e1444005889515cd229e6f28149036a4c9c9ea85ef007202c21fec1a5119a1fa4a5a83fd247a23fc1b491be91471a2c445c7270fa522160a48799275d213e200884e852b387c4428297052a3962442cea7053a3942440c32705a641cc8198cc3053a415a439c1af248d21ae002800b0476245ca40485986a60dd2426cf9305623e72417c0051c3619840fe8047105d212e152912e90930014238846d103a0cfa340c5910b4a168c340482f837606d441b88bb0cca4e9a241c00509051b1e0578194864f0c9c8509039055a41ca2e8c6c70c050e7e3d98691073d0f6e1ed842f283e174457c43db941252e2008c01107b51ade00886b68133004404c40cd80220332415c011298118de0088636902b0044756480d802228fa400c01115991fde00888488fdf00446f547c78022380a3d6c0111c151e9e0088e068b8b00442e247978022266a3c6c011155506ae00881aa8eeb00445304771802229ba3a2c01116d91cde0088b508dd3004437441cf8022073a394c01114691c9e008928887a300441e846db80221b6a389c011100109fe008827e8b4300442d040ed802203b2387c0112c4501ee008807a81630044058470b80224f1a37fc0112afd150600885408117004404546e3802256da341c0110d05130600884c08d670044a8d46a7802252aa34bc0111dbd1a5600896208d23004465e468b802220aa344c011110105b6008816c81df0044077467780224f6232bc01127511936008930c8c87004495e41578022055a31ec01123d118ce00887f68c5b00448fe462780224732312c01123a1))) (q (q (ReplayFast.packedGroup 6 0x77c27b804309f2287c269810900a6288c4be88730196189c05395f3009a01a430583dd006a427c7a290ad20ca43147fd8037217900d63f58f371e863d2401a84d887bb418484d90a9216e0f7452147eb896a1faa511ce371b3638ec71a8e4310df1cb44374a1f83be0fc24f2c2a31f31082e845905b05463e520c4c005089e000c84988931d2a41440c490c30706014433682f5075a27941054a1b80063c02074c005067e1bd450880e8864b11a4002832505112856084899c851306dca5a81a30511284e299859f0fa50c9603383252bc1284633089b78a1207f22cad063213a0a7481e409780ba025a284c047008606ea03cc38300f10a8648f85f08473166c2cb8563136d01a62c8859500d108b64ea8e2084430a842848221142208e411682a521ad28467a782a51eb1283e7f482a322b128360dd81b70076189a505c7ff0ff61e3c1ba955d10e528263fd897c9403198402381fc806f0f7401b42dd9ce20b741518a00940743747dc82b52275280614e8fac87df23f41f789f693fb0a947f649f99f720a747d249f791fa245c934828885bb0b747e0428d8d820a324eac9d5054a0a7488649d5a1c20adc8a846db807201040c542ffa2e60bfc7e741cf8786073a362c41f08c2230c46492dd263a51f494741258b6a0494ac84631a14e432415b9042839f172c40b81cf0d8a188431886da932b1e049324991875227c2244c3a9091123161d28c448e6f170c7578a590b4a165c26e873691471eac5d846e39ea61b8a445c6391145136639684d88b7f3d4c2df46818b3a1a021cfd263073d1a867a9888a85cb104c172424187ea090233ac6a10ce908be1178dd2910b2654002479783c222122e8c1e30ba10a0e30a8282851b0a340024215a9020b5a06dc799102e202410a8f5301b506ae1db81aa8ed317ec3cb4745876a2642045c43f01151a3e20388c48b3f167c3a245d59ea61a3a0c3d2c9030d01562d885d5074a3ddc23d81dd00a911be073871108dd1c5e330865b0ed1186e38b861a8db71b6c32b88048bab2de42ea8eba85bf10945e9423b84760b7a4e1c9c305ad274e70f89d3052e0a9475a49d39d4e0a6c77749cb83c618a431886c114f1270e3ae81ca840b081448640bb819602ea4dbc069004503ee27f86f301f524fe6358c81080631d2150c2a1127e437415b913c927f0a7415290fc855b0ab47288e6305623962156c2ad05520adc75a42ad9dde0ab475348b19d023a1c3f98e76914719341ad485b82a2050c01142d390b60b4c1578d5690b70b4c83982b520650ce60a181510671186e252869d27010d2e4ae82ca84fb08a42814007a40a216c1a4834b000e186c13e488581560184011486f805a1362176c05124f20bb20c8c58d0321174633985d090970d4c4db4463880e118a3fbc3532ae11ebe4ac811a8f3741641c0905a8ceb0f0453345a7966a10bc58c4583969214bc5a242338bea109449f41618bee4a1a0abc0df065904c62da9256817f04c401140a98fba08cc0ce84170bea16b48d686752ac624c447a81011162160c95795df07ca0f9c0548161017d054e0a9855d02ae1e9c03187ac8903169c24090fe8f231ea4791478f8fd2014a3c6c66108111dc63b8878d22ea0a5c8a8478d8562212a3b8d17f227e0a6c8b4462d8cc226b22efcefb1bda0abc76044e18a0613f433084e1081116fe2c68561114514f6356876c8a2f19840fe850a8a2345a47eb8299227d136632284b10cd6554a22fd2a724690fc60cf853d036d0f8e09980f885031ecc1dc828106a60fc43c887710f190bae4fb879b06e90a061a9839b26120a0434841fb85d62ddc0fc80d115a2034ca5a8bbf282617cc0fd43d5929e229443743bfa92a05bc22242fb8ac63c3428b87ac85d7067c28e8ad084ab1e648df41fb8aee2f34554807b0275064e1bf8b3e813302646f084d9000a50942e5881b07aa09541758471089a0cfca5681930fed026604c8a8900f62d2a04cc09903f317fc07e40998132079417d40998b960f8c1df88690a2247c404c84011abe05243cc83cf28862cc43389356813347c444285cb04320bec0a48799079e130c1bd81f903f6117caae85df0fa60264403883716ca18b204cc77d0b7e02622efc7af0f62195c303880688bf1e640a483cf06f6172c0b59357165a026467488070bd220dc0dc43bfa3e2144443481bd1b3a0efc1f1894708be0c242ef8d5f235a23d45438cf68bbf172c1f1893d23922c342948b31068e08a406e84ff0a0605ac3c781d305be17942ef86cb14010efe1f185cb128e117c18683171a1e16b42f9944128262cc459f83bf18e122168f88c3d1b3a5292005d1f70015130e442800a85270a4c26146c785261b1a4dbd5890015133614984cc93670a4ca6e4671852619c24d6c2932451173614985cc869f0d3c00541298252002a0bac175001526a6149948884830a4c12049a7ab96002a4d0d48700150336066800a800b001400541878526061a30bc2930c2d267e1498b62933b0a4c742473585261cd245dc2931175266e1498e3087330a4c1cc49958526379a3f7c2930fdd0a0e141800a93233264005478d8f1a002a0d5c1ab00152626549800a8eeb1dd40054985956a002a3b8c771001525f61498ab883f307e40054185852606121d5c293075525e61498a5c86c30a4c1b04975a7c2002a0d6c2930359) (ReplayFast.packedGroup 6 0x12c0ef85e50ac2158c2cb829907be09bc2638085004602bc27f89150dd2116e34287470bbd0f7e074840d0b32166c1b68365073a0dc400386af06ba3af445883df0da61fcc7198b3087bf0f7c75a436d849a092c4eb85e9037216641b89250800f17a4003845b042e0dc445a421781d21574265836d0cce15841b886f506ba0d9c357825b053217440c8850b042e3ad2285c2b107bd116e00380e90096077c1b8850b000e0dc4045c5e91169001e07485e9000e022c12f836b0dea22d2045c0e90096001c0ef845b0dea0dac045445b800e0b562f4836b1169001e2cc858d000e1f4a033c2d508b6273a003c00701d217a41b2929300cd0d762cb855d0b1a03a442286f505321a8c2af4067800e0d741a980e9098a019c07484c51132001c1b285e913a622d21aec0070ac2158c1ae83650aca23ba14cce1f13a613e414c440d881a3a8a285c08b0de9103676882b1081a13e476c44bd8b2e16342a591f4811717a42b1858d0372039427a8ef90045001e0748565097a142c27984f90bce0d0400280070612022c7558b4c897b03a42cc858d097a03742b2c0e90b321652206ced1055e37421efc0e90dea0c24025866703be15842b185990b1a3b6476689d305aa378c27a80af004631e477c86af049a1744740873113cd001e07485990aca16542f485e7000a0d042ea8ea31d4e3a7c75a82cb1c3e0ffc1ef8d4b081a07cc45b8c730746001a2eac55d0b2e16642c68845059e12f22b2c0e90b3215942cad2510de9085e07486f50d9e012c33381df0ac2158c2cc858d13a60b546e584f5015e3ac40118c791df21abc12685d11cde085c75c45658d9e1592245c48b134e0d0a2b2c0e90b32163406e84bd898a1f4a235c65b0ba9116e6f182b11b950b5616a89e91d4d0b5615782bb1d6906460c88eef1d4e21d4779872b03f503a64e8845b0bca11ac28080e90d6222e2074c58d0bca11ac28081df0196216c0748f07128503a62f2850108b60b542a4854b0b1a274c44c8f0701d20d12239c2991c3d11ae2cc845b06e20dac9288a0085330a646ea82971b950a6615182991d4d116e0ef85e90bca15842cc858d01ba14043ba88b506d60dc434f87d285ab17942cb858d09f613f426884cf0e9a0b520c4c1890546280a14ec45b21c20ad414e4469800a237c06c94ce85530aa4155445b9cda0a8c14e43ed87da0a7c151902a87db40b415a902885e71014ab1418f831e0bca1eec511031e3f2a14ece6d1f7a0a747d4439b9bda26721c2ce691cd617c2154cdcb0552370a1c1ccdb097a0a8c14e8fb0864b0f14417423788da04ac238422f91fe139c6db88368443271c4d6420b83a2348482b41d1861a0c3c5a5418f855e0a5c7de40d9904204ac10a80d3041608bc09582150ffe001447986bd052a0bdc439818f0cba08b42e68719017a0f243df837301b20694236886d046e19dc44083930e820744576418f8256001410a84f70e5e1c640c787bf22661ce43968220845f04ac00283c904160854410829505ee11b41bd88730bde1fec1168fab07da0dd2110c76b044245c2116c97d0ff6491a110c29d21ed082e16c812b8256034c105412b87360e0c117820b006a11ac002812b044208b4055902511d64cbc253826d255204e4653422d994e137cab286bb07b908861c18035000a0c9419f412b82560e0c117820b006a11a423580051f5e494c3b080f508b60cfc08284730eba08b4110838488b711a487f85a5073608bc19a83f1255218bc31a871a873700141c1820b006a13dc653412b870608bc105803508d211ac00295070f1e0fdc02988cd0efa17ac3f680410d2a04ac1cd83dd08b635cc065802288b71d9c4e389ad194d0f762908523094a1d4438d439b815623ac997839b0ea21d9caf9439b867e1a2c1364383800a082c11785fb11fe00d417a86c6864b1d74653422f841603642358469041608bc192881d0e3e212401a8005070617b42f780ad035e06841bd886d0ffe1e7c3c986cd0c650e0e08481b5194e1fec3ff8a0b10e63d4c3da859b140e1842192c00507fa22fa117c22f041600d400280cb194e367c0ca82f59c7e386415b8e2c845f208c105803508d211ac002875d11fe173427b84f9067e08bc17a80d1031e032c06c81fb0b2a16d45b593d311ee23e434c9333064a1ecc348921107060e6a192c5f503f616d4598815f0aee21b409d81331efa15ac0bf878100d612cc8478b5485eb3ebc38f8005064a33f485182f515ca3bd45904325800a032c06c83250d220e7c22d820d070719dc0958022864b1c7c19283831ece4602192c71f064a0e0e2ca85310e0e2c6a192c325053a3d9c8a943259ece443a17ad001053a401a117c0ff192a0fc2112c4d104ca133a105c005006a07fc1448004831327e47e9410ba21a3f9415a917e80d355cc5744035904211ac234832501d200d4123825904b608740c440378c4e029c034403581d2091c12c825b06660874192846908d60014227881b0c5a00d41058619006e3e3c7998f9900a208bc1c1804d90f622bc1d64037aaaa042c01b804d05460894851404d80a2417c830822f09e621f40269062844b014415182f921360894279887d213a013642084b72bf900de026803682174114151904c809b159446792170216014411782f920bd00de829906921620bd408540358f1a1af435f862d0cc2)) (q (ReplayFast.packedGroup 6 0x2b3a045c0e9157603240938ac501162b3c8ec81fb0636213a045c0c9024e022c562412781d22aec98d825524862b3c09d94b50be616b444b9441158503a60748ac5024e2b1c09f8ac1028e472c0fd40e9827e03244b080e9158e4bc4a5683f10a9a01040b380cb0dd61e9c0ab81fa82cf03240748ac712c20fc4a5683d9117e153413a8e1f02ce17ac9788041033e16e4192882f003e07ec19680df01761e9a0b3d4ad25e2067c2fe924721e616e2074c0c9011710642008577027617cc2d6808a819300140648ac302ce2aec22591c907fa2b12064c0210f6600145638ac1084607eca2e80e90e0e2aec6dc9405124a03241d08acf0b86206450c8a810fa9059e0028ac7158204fc0a3802103f5051e0748ac31e5e032209fd2b7159d03a60cf817325922b04562841512e9032647a91ad1cf9029e053813f028e101c06485f501d2504c9608781187e04ec97091f1164d051e06485f501d2504c0a38015164d03a60748ada828f052447740c98786172c16f828b02d605242bb8d39027603242038e990ce103260a4803d0aee04ec1e182df051603243778781260e2b7471780f1832e22d2064c149007a05ac69c83c30f6605bc22795db019255aa02ec5e900ba189a064c05b0c4e008c06481b8807b172c1e187b301e205ac69c95db06a61fdc781824b007a1cd402d81aa827f029c55d8577027646b447888f50df6577406f92a1158224749ae81fa814f029c61e8ac301d3107ca4d85ad1cf9029e964837d0bea1f6c0328c3d158a257c201841913e215dc952828b086604ec3c187852aee16b48d6857911ea1ea496e88110d6a1cac4768907115a24641d783170dad022e75492be810f1e647a985a0810b38f41444065810a021c03284790aee04ec2f985ad235a5104a0988f71306261c34c8c111ffd01964b1897b00ca265c0438085236e260c2da89570ab611ec21c95a72b4619fc4d589530f66204437d80a7011623d48d693d3027609fc4d840a79356037c9ae4065810e029c04280870b6a156c23d847d086e264c03288db01161452032c08702b602142da895710aa23d48d6860900ca04ea045c15b0202239c4059592810f02142ad847b12d6022c4cb8147131e021c4d880e9130e059c4b185b52b223aec47a898311b64b740ea80df022225ea074c96b027e051c4c78087136210643ed80850116265cac888f525ba53bc4bd4087828e263c0458997010a255c2ad847b02ce258c2da8087130e10643f189c9130603a437f89aa81d314bc074408792d60644043813a83231fa4042896b028e263c045899708f246b447a88f725ba1a6491a878110064b2440b8983114626aa0b3cc3d12d5051e0a3898712d602143b089830ab611ec61e89630b6a27220a3c96b12ae1c3a09fcc3d12c5022e4b589570116263c4bd816712c64a6462a8147027e20aa0b3c0850ec2260c2ad847b0b6a057c0b389b10f5610d49fe93de82cf02142da87611306156c23d81271392261a045c96b12ae022c4d8819112c6059c87781a70c864bc20c8c08512ae25ec0c889831c82261c2bb86ff027626acb0591ac832302142da855b08f627241c38987061a0c5437689aa811725ac045842312f5022e0428c3d12c6564447a92dd0fb620444bd87071356021448484071e2e25ea042c957134a022c4d5808512d652b497892b70d2a4a0c4d884110a521f6c0748537132d02164d28085256e26c2042c085131e1f6c2128191132e11bc4bd4191811626ac4ab89a5010a263c3ed8425032254244b1815b0d1e085c0eb8986842f02144d2898f2a12258c21287db0ab611f46cb85f71cf9075e06e93cf0dbe137426f85f9034a1cdc26080df094a071495488670df60bf20c8c537134903a623d847d0e0a32ac28640a781ce25ea045d1d91349021695689a480cf096c19e403593a203a416885e90bce011c500837106ca277401a83ff0d82019a01ac25b043a00d416885e909ee1474042874b1a4102166ef855d000e214c51140358116387c2c68085048e377c168800703be179c2f28597066600d419a84f70196075c2388803047218b4053955b0a9a09d45218f1881d317942ae800710a614042f481b506e216642c6808511321f4a045c2cf0086077c4a480af11061f943108937047102162f4836b0369019e2f485e7058a0ffa003c085000e095c0c8400781d2021404582170dea097412f824913ae001c033421785aa0212045c36b010b03a404284f913b9021604280e90dea037407485990b1a131404583710fa5022e04280e90dea022a0c8c0e90dea00142ae85e50b2e16344228507091502162cb858d0322021412d8259097a135c2a48d2103e502161b680e90096077c2f28563042e0d7414c86b104de131c04284ff015e008a1aec21706da03a40ef835d04de0374262435d8bca158c2638085019a13fa10bc36d03e6001e07484f9000e1fc42cb859905320d7448a845b0abd064600387f101d21664002846b05320644a198914832303a400283df08d60a64206859b0796001c025866703be15842b1858d00ce13d405780231df2021410b86af0ba23af40c887f31d6a38546d9873102f607ea235c599006a0f4a1efc0e9000a001c2ae86670b2e16341b8836507be21142358937006a275c85384cb0fe63caa265cde905763c9a1efc599000a03a41b680070fe2) (q (ReplayFast.packedGroup 6 0x97212fc7550e8e12a4374425d8e3e3694590425181b2086c41c812b047e11b40cf81a5089908fe11f80d883af094412e829703ad0976807900b0ace3fc2128d0052012159c7f7418f8a22063c1ee421b968e036606c800504ba001410d86c1025623fc128425d87ea245a128c833019206b2124c5ef0bc617a41f9897084370014128812b05b2086c1f5846c843704ac10d42398b6a4ce203ac05100e908be3d9839c84433aac1108d17063608bc44a8ba4845f08847558d170636236468a8441180a08bc09982390f7a33e43b9810111ea15dc8d68d108473345c18d8c57082e33ac42594b0845f08847558d17063623642208c051a2a08bc39184170f7a52c2117ceab089e236422b81da84433aac18a830d071a0884a568c3884430c5475588d901a215dc6c991ad150e23d2105c20b05660abc8c9420b9fda0ac47f141d1973e10bc5da41cd85ae02e411d418b853a39b2074d14d1ed612d48a7409b80ae189a037c1df03c60b62031c3cf02924b446f293271d8617bc36d80b0808f39f40318b490b5a17cc0238b2928822b7c61e8063169216b40238b29041609fc5a6404780c62d242f9809b00de2b7c02394130f020ecc59a409b80c62d242d685f3013608e459a409b876e08640318b49235a23dc34c85ad0be60d4c49d814906a60edc94a8e7f0316026c78f4063a3b202845a292b700c502862e193ec80c7018c041822115bd018e0e88b4b0e0a14145a686d30632018c5a485830af9018e0e88af316962d343ed80a100c6073456f40a18aee04ec2828b4d0fb62ca40508477187a4bc44a7801501d204cc999815f262907465a58705169a26341108adf045e4bc4a5680830d2a4a0c03184110a522ca49ef8951124e103c0e88b18845f2d2c3828505169a2d2441385830bea2c6438f93ef23462ca4a26855684432d343ed81cd85162c62050cb2915be2d343ed8db11ca901c606581b680df01bc12e91d9169a2d243ed91ad11ea4b74964816f04422c642d3881129de1bec5a2898d10564d72037cb4b00c6097c11792c91669018e5a581730bfa1ecc4c692f10b8652b458c84c90c16010438380ab0a320bec721802300c62002023c047166a01bc5a685f70772005456f94131692092440f8b4b277e219c4aa8cd0808f011c1dc835306ee2c6409992c915be01bc21c801502b62d342fb85b10fb611bc5a28363199205fc7b0885516922474b088b4a80df082c73e4047808e082c5a64047808e073459a404787721ecc4c68353250231e442d898d25020ee442c80470f660d4c63c868916324b2456f8439026607dc9288b43055208741be801513160194050806f1692170c31b86e3050e1b62037c5f70fb64be475b8ee31ec206641d6807100de20a20e6c3b907b21f6c00a8b190b4e073456f846f273e4efc5a28b4910ce58444aa8a171695073658c81cd033e0a62154c0150b620ee42c4815b15be067c964820b1632169c59a8b4d0af22d2414cc9f316960f6c4ba428b887211ba13fca451631073696481cc84bf4ed40e6425d931a084c0e7820b027509262e1935484730f645a4941327ee2b7c0e68b28845f2d242f980150b62181465d88f484174adc5a485f304162d2459a898d28262b7c1f881cd0889082e00a85b1034a06dc95b88cd04162d2409988f511ee17cc96e8699239615b45a58781237e225c65c8b2884174adc5a485f3002a16c430241cd877e2cd40cf8b49131a05cc2d38b19039a1f8c06f822110562d144ba92f1036e22fc13a87970f2a082c2ee830906162bcc0aa83b50ef204ec13787a30be61abc9388b428443067c78a421791a6181a100c621051d075e80a90110ace3fca0eac7e9123d06ae200840714f9042e08581ab05760adc7d441ab9c2244020d3c6f30d9106463b287670f9d06260c48d40831b46fc0b5c37126c9059e37a850282af04ac4904147896a24444208e44827f0a8c8364127802a0ea41d28aee81d30e9c00a40c985520aac15782b51ca1022e46e8514810b0374280408381ba52b200ac015158e007c569808508062b140d280a7159e47640fd945d15821c1c0418974810b007c5698015158e029c56791d903f6517456087070846191a041c4071a421b4c8b8822122dd0056093801f15a617d40428abb1daa2b040428abb0872020c064808b002903265608005061e0c2c0fd89291579022e041801f15a61f6c5608085157610e40d285f512c2022c232843b15861eac9a98163129a253c34c88a50aee04ec2d680c9066a3b740fd94e51592167c1e940c98aee04ec3d58ac1157a08041c78347127622140db408b879208da00ac01f15a645dc21d80151585020e00f8ad30fb62b040428abb0bea0014095882103f61c1c1878aeb010625444a98927263a103c39e86010a521a1c56485c72566470447594b4810b0014560801f15a625843b08ac319ca25344478085025620840fd830f0e1e022a042cac1003e2b4c00283c9163e11d411b8ac50612101413a80850319022e00f8ad3158a101456082750da60b0415e80bd03ce21aa00fc08b158e03a455d80c9027e207496a8ac50862007c192861708ca2b041b0948a803f207496a801f105e0d84a67822f0b7104fe0458ac7027e5094562408381fe4a84041413f87b2022c56380c9103604fc417833f0c2d04fe0458ac7103625842d04127a55a) (ReplayFast.packedGroup 6 0x9fc14982970256377c8538865006a04243308005002a0a9c15882bf066a25f45b58b25033e569c57442bf94220012158c29304fe0a5c6ef8865002a001409590a701660a9c01a81090cc210144db8005066a25f459f8b17033e569c56e42a7967a10145b440b3852e04ac0594297852e0a961e2829883d31e3448a86bd0d7e07a423985f0852f09fc1498005106e2804072895d000207ba149c297052600140008658852f000413f800519864344149c27f000a237c002812b09c909fe149827f0256120a149c293053109fe24e827e852700040028301078a000413f8005008618c2127d4d5049e042a13fc27f000a000409c427f800a04ac08481d7057200d44fb426f8bc60a32021c043052508aea868806817b02f4152829722c9079e15882da83af09bc153413da2b60a8c7f540b3800a0d8405940bda2560ac489e40b3824620bc12d82470666096419a812b061207d4192821d000a077c0f38237082202cc226822b027a52b41b880bd0196202439487a70d9e13dc27c80df09a6075c15f888d11220c1c8ae8f6d22ae21bc8ad41d78e3e09d4521912905f2468a059c1f503be234c0eb80e5037637640da827f0d220d9c67f84f701660e7433d861083af234c0fa81f703be0dc41b280ff03ae1c4a13fc1df01ca376433b83671b92168c3e340338066408a091c12307d200042724053824608540e58469025627d43f481a500a5048e1f4812303fd097e271921a82471e6416286f10dc20b4c09183e909e2034c16a87fb04fe0dec798825f0b7e0d1213fc0d304fd0b5616a827f84fe1c0a16ac08706761c0a169c3e90dd6329a167c5fd1b310b1665383e880a7014c3bf843b06d204f2161c39107260dca160c41107ee109a15ad4cf030a02dc46f88fd0fd20e1415a8def07350af601a8661142a081215bd37b2b150ace3ed91c6855f2b7c1868ad88553018c0fd42a182f601d214ec3ab058501d617c807506450a660008474852b237c10a424186e209043ff90d084bf0bdc14a8872848309043ff825e848309041b888ff11e60bdc14a82988483090412fc37113990906020837111fe0bdc14a8299048218bc3dc87c101fe18bc3158f6304bd0a6635e86bf1e6109061b888ff052a0bdc3aa865d09e21f0c0698f310eee180c00b87d7038e1c849c14191902e036c3cc8e8c815f07f41b58e38809b0644026835105b2090437c876c809b0d4413f804d1ea6329c05788bf058a23f437281a50c42284a146c5e9034a27da0c8c327032209fe1e483cd0675090602687c90d5a22e4318404d8d361a943568f5304fe22e41bd82410f761d8c17482d9055a02bc3f781af1e620134365888b0c050906356827f11720dec2938f51051a0dd465388fd117e381479882410a550a3629387b30fa2163442c89f7194d0a1e37a835084ff09fc11d8763057109fe35286ad1bba07f2137c26f22be0aec7e3426f854627f2135c32b04e108f6848823d1e790976194827084a3043c19d424d8c56188c32b8340845b0ee4326835706e9019e03382d08317237c0c5421b8b264fd2105c6c1041225b425742098cba0812103c00109ee183a102c6c1081104e610582fe81df394c50782bb054a3efa06cd1eb01dd026e53284051515006600c8f43232e12d48cd401980323e0c25b9198803312cc00c407797022f6c63b91b718b5013637982a08087188445d40018256086c00080431c46389405781950009010e10d8001015e0014146804304d60652021ce3f056238b2000c21b02560014a3a80d909f213dc00090730d7240e482e909d210a426c41b8839043a422c0218f3f04c2092c84f904d0c8a12c439c866d05c20e0410286928087087484e802d0966010c826805105c20e0478d8076808712cc016821d049a427c322873910de0fe404d90a2800304ac0029475043613dc27c80d90e6620dc41c821d00020a5c831906100863ce401684b3009a411412690650c8a1ce443783f920d2026e28291de809b00b4028879b00ee20f441f921711a20824309848680870874130824b20ca411432284b10e7219b43cd8693121a243c90b88d10e920822000c12b000a51d410d8837043a13dc27c907720f2010c39287550e8e41ec83f8645096219ac26c886f0d26000479d890d0496485c8238da5040d010e0958e23000a51d410d883920e2389441b821d0cc2010c0ef822d027209841259047009a026c7fb404d82560014a3a80d920de0e0483d866d20ae113c02691ee82730014095821b28ea13dc83c883909f241dc41b821d1e7600b42598251049a411c028813920fe369493c951e84a33cec10e907b04de21bc749907e843704ac002821b0493092412882af0546415a128d4b320e50926a418f9284370014095812f04360b4a11fcdbf1c460abc716421b836e52d40d1834a83af1edc63c412f825e428483e82af1f3904be09782bb109904be83982b31f2d03fe313807110b5036641180d9043620e4095823f08da10440028365025e0794056883707a2067c0d280d30086008c12485ef032e0d9cb0284f709f213c4367825106ae08341ca825f04fe1c7c07f825d0716206c0eb85b50b5a56820ebc12b000a36940eb828705e633da0ebc0ff00d2075c6884287a7a623d447b81012562557c5ce93b117f109fe253851b0a421aec38d867300ae09ba12ec20d0256))))) (q (q (q (ReplayFast.packedGroup 6 0x23d496e87db17fa28bca774159969e056446c8d8282c700043f481a5037a095423f81b70196061436c4159969e319461387bd1a9a0dfc2bb8d80828b0e9436240f382c616d41d28c8281870de43e18372817f189c05f40a9979e30d49898d60803b00040a2801d1bc202a41d0857705260a8c0ad80c31a5a34ec2d880f316620c7446c80011a5a34fc6758c8281e700040a2801d1bc202a414982a3018634b42bb8d3b23b234fc8d688f502024c4c3de8d228187051400e8de101520a4c15188d902b2030c59887bd000206f40b285f5258e240446583a11d3a473a061c001028a00746f080a905260a8c46c81590bea4b1c47a810107423da4039806b02b606f43de80c3071a0cc40df8e9d1a36109c07941bf8002349468c8555033a06fa061c5f5258e2404465846301850566000815b037a15dc1d08d291a6e16c415381591a6a2a7c6738311126601ac03982451a6105660ad87db02b2339a153c3a10aee34dc2d88b31000234a418e8e9d1a3e056c913868f08c20e3446393332ade4e12151c2a311b22eba151c0010aee2eb45d98ba9074216b49e98901119650f4551846085273784158829318ca23646074293803a0514632800118263024ac88901119628745fb41659a32109c9cf40f3875216d40ad8c832b260c2418e80df247e2cc2061c0011a5a0b9c68c40a98aee000446c8c651bc200740548d2d181234a45d48d270bee16d496388f70d32030c0798d24818700046f08ba9003a34b42fb814500e6519c7b040a991b231946f0801d028a02a40618c13181e30345b885f70b6a564403988f718161a6407940c382ca030c5d98d3f075217cca3384ba818705942fb80c3175e16b45cd842106220ad495f40c38bee01ac1d480730b62422c203838d037604cc9c2885726661a6446384bb0ad634c424280c31662541467341659a6e34ec5d685f5075212ec0b2908a815323646328de1003a051414980a91a6e34ec5d685f507523da2054c145003a378463288d9052602a47418bb31a7e0ea49e640a9828a00746f08c6511b20a4c2fb82a3175e16b40548baf080e2a9c5cd40a9856a02a415342b588060a9e3de8ba6854723640a283a902b616c4845818308064ccc47c95910f7a347a149cc13181e2dc42fa83a9211605f40b2c40707c503ae000833c817b46ac075401d9bc20ad415382a3028a007405e92b7263247ac15f8133028605942a08441087a297c52d83170576292a0b2c9d916e2303c60689db0b6a17cc8d6817d11ee01ac0398699181605942e384a309aa1f2414942bfa5e2233407c8c0f181a301c18b82bb8802227a05ec0bd056b0a9c151814507520ac64dd854116e102f600080bd088223542218427211902f60008145054e0c5c05e80db067902f68b184531b8e3a8c1f782cd142202f2153c001054629442a08c088547000415182a7256e34a2153c2a705464adc68f814505620ea40ad89991d2e008418e8868854f4adc151814523962cc415382b19bc22eba153c3a9136a339a151c145054e0a8c6f082b1056a10944a3846107420ea42bb80db175a2cc4478870717350ad618e83170dda2cc2158c001037a2e9c21383a90b6a056c977936d19bd0a9621282a4854f000415187bd1a310a8e00083d9037a109c1518947282637840a285f30aee2eb4b0d83a9271a2cc2151c0010aee0dfc693414585322f5c151814518b10a8ea5a80d315dd0a6657789ff0a810516000821316622bbc1518c6318b627fca09893d0be614c4630814518b9084e57782a318c60a6463389ff102e084c63085f30a824de45eb941318b10a964a3846085330a6463182a391b22bba14ccc4f0002316c1528bd705320a8c5be959111ea15dc6308aef150e0a7214cc2a7053211fa153c00118b60a945eb8c5913c24e7c1518b7c853300045988c5b054a2f5c203829908b10a964ff82a316fa564447a92dd054a036457742a58002316c2088c4f0fb649f40d494ef0df62cc462f877b15dd0a8e6f08aee853b000462d85f50b6a2f5cac888f502020a7495f84070662564c4788c4f0896039c1818c5f06de445a14ec00118b60a662108c4e852f1b3c11d4209a9261902077c0ef0ece074a09cc13921a2085411d87ff041104e60008139052e373c0e94297800208641b8899a8273000410c866503de04e410286c10ffa177c0d64237800208dc6a54087879a021a149d44f0f8a1a7c43b423780022f146be8c25033a244a0b5c001088503ae075885a800b27ac0b54001800200120f3c237056a3bf2059d4b511bd001600280b303ce18c2144c621299508de11b812283cf079c059800504ff0a24a674237933a0ad477d41e7816623fc273416b82d6079c6f8910a83cf079c796416ba2e6079c8bc412b8f9e1f543d8864c816708dc0b58001053202cc417827f025508de0b5951c840f1bd450892b882d702cc00088848167000405991e282132d5c5a9949b165502ce11b80b302d6081c01a80050bf20fbc0008482816702cc000829313ea00d411b8005052e04241f74297866a000400280b3034a00d47258f110cc225f2149c1a506e206d20b5d2ad054a0004853816b04ff00147cf82bb0546432413f906c846f0f1411b416b800202cc0b589f484ff198448a86c1066a0a72095c001214d02ce13f82930cc20a5c059800523d60ccc0fe40b38166) (ReplayFast.packedGroup 6 0xaa447a92dd054e393403d813503b62cc40d48ce2854f000403d800b020e00fc72e82a911ee1a6447a92dd026a076c41390a7080e17d43ed92c906a60ee428f9097101e0a9c2bf81fb1b0a0ef41d48c7e855346b4ac88bc6854f000401f92c90a3e397403d8135121606a447b8ba11a061a6415883a918a5076e01f8011802204d2083d1f1007d01ee01f813500f600468ec801080f72a6c09a803f1b16041c0058e5d1b0e16b45ab807b1796076c699826b828a0c6c18f41db9536041c01f8b5700f62f2c0058d8b259230bcad38d08820f23645ab403f807e076c083826b054d05962ff81350a8603f40ac81650e0a10940ad95f70d1e065c17142a78b86018c46c93ed002a04d40b2842502b20a9c4ba81972bee1c145aa42a782b604d40df868f0e2a354a135c10718ca076ca56803f250617fc09a80fd166e100c109c0dd09ee5382083cd5503b600fc0318bcb1b1604d4109831b0802321c8398c2f020e06f2109c13500c62f2c6c58083185e4c4c4338955283e34220edc1350016076c1098d55080215dc1538083185d084e09a81db007e002c2018d530aee353c8d688f525ba0aa20edc00103b600fe2bb813523b2002c01f83090426353c67785f30b5a108c95f8001026a00fc1098cef084647640058d4f0b5a3554203832b127e10a45228a1d1a3637dc5db4213800204d48ec800b007e0c2420c82131b0e0a9c6178d090be616b495f91ad0802240461e832b11962f2c50e893e842704d420c91d9001600fc1848403086507ae0008444821300042228452807f000409a803f187a37dc1e7844708a500fe09a91d9001600fc2bb8725021251e41098bb71aaa41cc0a284071a360ee4229907108220ea42bc8c6b0f521ab40f9907b03d640ca109d1d9001617cca3c837f042630bc54d93f71a661adc5ab4213826a4764005841928f24d12084c1351a9e2a445468d8712962f1a01fc13523b215dc005803f1a9e2a445468d870bea252ca098bc7187a30a201fd1d9001616b401f8de502120b341098af5026a2d5c59b801508320ea40704213887e379409a91d90016084c1888cef174204d41bf84190b5a0c7c1d4801d01c21adc6174213800204d48ec800b18d624fc5c1837f125e2f7435b8212821300fc0dd81511bca15dc09a86ad079a54dc08481f30476270c76b86150eb6209437b4109826a114c20881bb02a247641358108807f04d48ec82d30d5a0f342298411007e034c084c00b0b5a04d45ab8b37080e0dfc1598109030e2b8201fc3cd03e60e3468685cb029200fa169c13523b2002c2f982cd071a2bd45ab8b37014e100c4c842cd826a0c3418b8c528323205c0108b7b1c26185c41b8190858b1cac454813a81c7037407142bf88c224144de42bb9c9e1f7c20d42b58e0e04d421187db126a06a44de8407129a0ea434c8af502760ac62d885f70e890aa60d48cee854f35541bf8d868547507c5fe40d581aa361a14ec22d0c050a4e8ec82a8850b108c51d8a63062a15fc2e792be826b000409a42838e22056209ac135150615045a1413580022d0c0008c210a3e000467d813500162a0c6f08577178635ac67095a702b617cc6b782831a861814a20867f11ea23dc692828b020236e434c83b906a605bc0ac81c50df624ec2a280df13de148c29281f50bca1a02141c001026a002c2bb837f1ad509ae28e80d30aa254d209ac00111b22d0a071c22909fd01b65358541166d00468e5800b0aee00440b7803d00da2f2c00587bd014d01b61dc8353259216d40368c2f1536361c4a3842511e217cc8d6867f0df623d447b95dd0d32037c49d80e3026a32040fa8d090516056464b8b56826b0ea418b82a481c71d146408a1d1a1101b61dc835325921f6cac88901119601b46148a8f15222a342128789080e340c1458a1d02b231ec141861b0c9a21c2036c0012b2223e499988f70d3223d496e87db0bea16d41dc835325921c9407187810f0a1e0c1bb851f026615e48e1927d0ad605fc0c087a908f200b41d4806d0d5a1d142038851213d01b65ee8c531c5e1c340cc806c81c70004ac88901119623dc958869911ea4b743ed85f50b6a55a449c845f0fea101c09a813708f2192c3a2851f0af2470c93e87a90f4a1ad40368bdd143a2ff2036d5911202232c47a8e2f2bba066c0368c53140a038c93f406d875228749e68a3700d900f60a4803c84ab1ab41e681f304d5004600591cb04aa15dc14282931a662eac6978ce31816564447a95dd01be23c437d89470fb629541458a1d150e0564595801105390a4e3d5841f05260a8ca4d4293985e46dc5e542858016472c12a8c6505260a12151c3fb0b5a2f1a149c41f0f562d5c1fd8014850b319459542559bc230f42bb813b235a23d408092dd165639346208c2e802315144918591002109161b8832681f30f341de400b801609146a840d99c9a0e940af83d48017000454a8b53001630ac1ec86b7088a0362005c0011ada09545e4829316a605e407c8bc916a604cc1228d5126262184999815b084a2a5493d91c90afe34c41dc83e102fe0ea40358c7d054623840f9832910b6002c33a8285045a1a0a151c2451aa20a4e64e8d0484ab37845a942458f7a2d4a0dfc31b16a906f60008d2082cb059461591d90fb630b40de8a6317f906f62018407182e2354570416582b22b846f08b752b22)) (q (ReplayFast.packedGroup 6 0x543f083a502be051424981832be2162c09b82ed093619ba166c15b0b6a0ea464142c1893e002a15fcafb15e20dfc56a42b78b82002a15ac707057d09463b688a703a500060008250855f000415742a980020b02033c00100cd01de0008076854700046d140478002011a145c00109010a0e0008318850300044d9427980022fea138c0010ae5072600081c8849700046ce4219800208620f8c00103e108d6000833a843700041a1421180022ca20f2c0011699076e0008d4483af00046ba41d1800235fa0e7c0011af9071e0008d788387000463441bf80022ed20d7c0011a8d06b60008826835700042244195800234020bbc00119d905960008c2282bb000460a415980023092095c0010895039e0008d76818700046a540ad8002352204fc0010db101be33181b8806f027c2f485e30bde004401b84f90dba01bc0d6821480df00dc36e865f09e601bc37a86ad1482039c393812b0e8e1e743268853094249141258684806f004404f803727d608ec2a48dfa806f027c00880ad0bc617a40ca947480230004037809f0bde17b42f185e9006e030c0ac86670dea095c49b82cf0d8e06940d780110892286c6ac889303a211440e14159813e030c01b85e30bd20572061c001006e027c9f585511242178c14681d6806f01bc04f85ef0bda178c2f484f909e6197c36e87590e961d7406186f50096091c49b833702b2097c0cf8036827f04fc7cf4159809617bc2f185e904be06844818f4d092d030e2f185e90bde06b4a67406f83be078c037815903be078c0f2809f0bde17b42f185e903960ec479880c282b313e43ae94ce80df01bc27c843e8197000400382191139026e00081ab013502fe47e84fe8177171c571409f836e034c0ac85e10bce13e427784f5008a05940ef86670dea05dc0df80cb0cae18940e38257113224dc0e7837106ce1e749f48ef92566135c10d809f0b4a02ec05f41cf8fa6086c6fd41c78bc2179c29e86c31e1204ae35683cd0d41032e27c815902ca199c37a81bf02ee01140e3867d0cf6073c00086d503be179c06587ad0d2204ac22595e106be0d9c37141cf800219ec33e86d509ea199c0ef85e7008a24dc3a8874f10a608d4065873b0f5a1a44763844b2bc1071e0b286f50d3a13d427c81590cce05dc0ef876d04ae091c49b924510a6395c3d08ec70b3e15dc371868509424fa20dfc5e10bce1b1a0bbca4102cb13e40ac85e70bc205763638ca682b305640ae80078aba001c429415d89f20bd20acc00109de08642f84135a3b6002a098c4d3001504ae0008427088e1dc2073c3cd0255035621080e70a5e1c24a6181c502ee552c2c385d90a1d022e14585db011502c6860800a8117039c145889b19ba175c43185850115023626f93f10015020615b89fa80f707cc138406d8d9e201a01fc8c5191d007e20b8130802302345d192d10102189a005c03f00224adc0054011816215dc0368011235a01ec6144011816215dc036801111ea4b746dd82a2802302c400f85b5026a00445348a6d1a9e305c2f991ad084a3b8cad1867f11e24be447a88f712a6203c37e8701032e06640cd95dd0d321e941e381b480db0044036803f026a007c058857702ca1e6406a815d02b105968d68a8f0a8204ea0aec4190fc6067c0da8133295a01042da88f511f2240496e93331196470c542818108560e847a9872881ab14bc4ad92df191d02c609a80b10022354c20c801f0b6a15dc6c2837f0be646b461693f711ea067ca568b3125ba06d402087b302de0ee440693bd0506341a058c011007e205c8538b7b00421b9c1b089b7097d007e09a8011007e007c0588bb703f6205c13c90a68163007c09a8011007e026461e80b1084a000440b81c7039e4dda058cc3d007e278c385401f81aa00fc00f8c3d13c64f5499392d11bca0f3c2f787991eba02c200fc0d5007e271400f8b7481ab004406a8bb706fe15dc5e340d5802215dc03d837f0be616b4a208df71a3501ee09a8947084a1c94008803f0fe2353ca96893d1b1a035409d4011807e47c4a5a8e5d00222f1c03d8b7502ba002ca3c85f3288216cc5d5415d91b2005200fc541003d004601f92b7026a11fc008831b00f600fc46681331cba52d400585b50b6605146058d2f14ae294c212815b1dc6568c33f85f3235a24e4478817f12a64be447a88f70dfa1c0440781990336577434c87a502ba0eea008c07b002200fca5a8c2d256e16cc0058107a36e2cc203dc00108fe004401f88cd296a010421e81350a82032c394815900f606fc690871f1d7e341a03dc0010e4a0c6c3828d21156d00fe0b2807b026a041c1498063007e06940db9283054e235400a41438f660d4c1dc82eb0285059608385c3007e076c03d81350552059410881bf08fd084600082cd0f66041c2e1803f06a60ee417581db250606940db807b026a0a040a18407136641ca0a1c1a5036a050c020842b04210a0601f82cd03b6041c03d85c30552059472e8a99056a28e2108c3b906a61ecc0d280cd05021f1c108861e859b0b340ed810700f6170c154816516550b360ed810700f6170c1548165007e39740d281b502660b3409a42a9807e069408381b51cba04cc0db81db250601ec09a92c918ca0aa4166ce4d129e04ec99985b109250aa609a8b3101060a9e369840709ee4282083c03f1cba041c005807b026a) (q (ReplayFast.packedGroup 6 0xc57280150772011c01e8403080e2cf41a9898516422a841bb8afb143a04cc1d48388802700a40018047007a004c201840708fe2cf2009c0130f0237dc00a8577027616c401e83b921163cfc0bd88e480271e046fb8015001e000c0148ae502b6268c01e8577027617dc10c87b300d600e49328133006600e46fb8029077205bc0018047007a171c3e0809d0026429c34b840306a62cf2019c05d036900a601e8577027617dc6fb80150772011c00791d903f20134035802912d23b0c7a9815b02662652014c0390b864a0c6fb83b90f6600a404e80330f9900e60a88039037500cea39816f0432025c34885e9102a0da40da40298c1a0ee401487bf04c2099442c80328053170c94183b902de1ecc014404d808e47640fc860d0b864a0c01e83b902de1ecc007804d00d201c4014cb2d014e0a9c01480cd035649ca053c1b70376068c0a5885a80e30ee403487b30f7e01c420382a70da606dc0dd90a10346216c1058c7906ca07fa038c16f117a261421581ab2422008a034cb851ea50136023860d23b237dc00a83b9007a01a402681df1ea625bc3df83a9047901a62038283046a41ca026c04723b20ee400780290083086c01940298b86050ca5a4003808e00f42fa800f0aee37dc09d80150b5a46b447b89010d32232c001802915b20b7c50e8ad50562101c15792be8053003c4b38047007a04ec8d688f7256223d496e85ad00ca0a8c56e80e1268a0fec9de84031262558c1d482c50f521e943c286b515aa03d45734003801e37dc2bb813b235a23d408080150432013415193b1032e00a41ab8003008100ce0d584528007011c01e84071c5a08cc0d38002805337dc00a803d001e15dc09d91ad11ea040402682a32762065c01485f5077216b447b86991eaa05bc3d98032809b00a401e85f5077215dc09d85ad235a23dc34c8f5502de1ecc0d28353006724ec63c850900e2008a014cdf7002a011c01e8577027646b447a8101262623dc34c92dd0b5a0ee42fa837d00ca00cc1a9893b03b210449d8867f2b2606640cd802907522bb44788a8729de3a442198af7080e2422014c15b279a3adc8418029009e07745ff403382b6011c01e91ad11f24ccc2ff800f057e0ea424493cd054a425c75b800b00d6090c0d681330d5600ca020c577027646b447a81011bee00549d8819712e9003e0238145007a003c73e8e4d129e4ccc2d893010925003e0208981001e17fc1f8806903d5003e61e80150aee04ec2d8803d0bee01044c08211165e46b447b89010d32232c053804d080e2c5407b8a9d143a2bbc1e686ad03e60cac05583bd0e821e041ac80cd052e003a07bc211162a2cbc8d688f525ba06a4598404d814e010401e8211165e01345988285162901361088577027646b448088cb187a00540268299143a2c52026c577027646b447b92b102c21e0402680ab8d5a0f3461e86ef03e626241958dcc809b1ab41e6821d0aee04ec8d688f7256205843c18781187a00542d882b30c921b3c392898112fe067c2fe80650da201340fb859f06b61f4c2c685c50cd202aa053c041042200f45978577027646b447a92dd187a00542d885f712fe019459384032ac624c43248783014e2cc40b88ee913e215e435a812707521ea407ac6ad01573d5c84f40a78422100c8d689011196584c58a408b835a429a020c173033e00f496480470516022c05380410806429c05591d9164225d413a8978815700f40d6928301fa084ca564041851613242fe8b17167a4764a5692f1250607e42e180410156146417d87070046390c48d40a782e61324964828b0116053c09d80df008e1d0c01e91ad11ea240446d92dd1196054c58b81110352029c59c8b3f143a03d407b8af1077205bc42d80230d5a06ec2848039058609b20a9c047007a05cc26492c90516022c0a7813b0b5a067c3ee8403238e061c4ba414f833e16f40da81b70156054a045c3b91ce901a69648211033e00f459791d9250603f458a85290e0e06a44a88927278a25d201ec577027600f45b491d903f201a4599813703ca2c9411082ba807b04dc0348b3303ca00f418983cd15fd01a61dc803d964a00f45a087e303ca01a45b5941f14c6254c200929100c600549df808315d100f60348b6b03ca00f457f808b16662c9409b83a9259226e2045cb6b03ca107c9c78a71118500f601e8b3300d22dac031801514e207941d288c326162c9201ec06916d61ecc01e83532592005463c8ae9164a569c3838b690b86277c59292c915d2022c5af81e505be00f400a81a5029e027c4e08a73266d053e0ad89af0fb2189440884a512a64a44a8081c4826f018c00a4069a3b22da409b8b3300d200540a7813b03062ba41bf803d1681060e0348145987a0052034d1d916d207942bb813b235a2404465806915fe28745924069826e2ccc2bb813b23b22da40f28145168205bc03491ad1202232c47b86990be616d40bc89af0d5a2c94866832b03e609a43a0893b019a0e4c4d0863a828b01a409b92c9166501a68ec8b690aee04ec8d688f503ca2ba447895dd0df6037c9ae8068826f47645b481e5026e2bfc16785b503060512167c1e50746053c09d85ad0d8a060e1888b24826f087409b414f829e005209bc7ab03ca107c8ec8b690e4a15dc09d85590be616b48d6944111ea23e45748c4725ba4ccc61e928f1026) (ReplayFast.packedGroup 6 0x197c05390a7019213e400d80cb007208140f880b4807313b429990a7095a048c0f194f501b222742cb85611b5639646ea8dff09ae184401c80c081b312b42ce8dad1bae380472d84d70f92119c06040398cf200e2064c5e70bc217bc50440bd8b9a48e469e80ea816f128c248865f1a7a07f205ac0cb04f62272053c0110035025e06980028037000c069812f00360922032d47f02d6063a00dc0030f5e0194053800309e6152c005801b122a025c4ce8eed1dce12d46d640979b563b9425a8eea8037000c03290a70a9e006c0d64065814e000c03280970236229c3b74065814e000c3ad8064814f000c4ac811b214e1b043ab896d0ff619542a7813909d21f24053828f016e039410c80b51fa9029e3608655027225b49b280a7016b0aac2df8a008157075440340a78432369a04bc4f30eae1d6c04b409d82ae0a0404bc5491b82002a036cf3f213e12d484d40698aa2000a032c11b12b2094202dd1911f0208c4892405980223702020c2ef051a06da01dc763214d0076001804100da06ec01d843f036e189c02d806900b201941b88365245e383400e405980b2010402381ac808306dc020817481070474001402f805e18fc3288653092e4682034c1bb06d601a203cc43f141901b6036804d087e06ec05e800280e303b4001406da96a01b402681bb06d601e2036d4b5035601b40e982150376054404b843f140203fc0418070812f06ec0a8806d03a6145c10a40778242000a036c1bb02a20524229804d008e10fc05a83390a7201840368365044e0e7c03b40719bca01b422981bb009a01840388365241201e611d917d042901c6023804d00c201640dd8365035a087c03b406d800601340308397296a0074a3f806c80b310fc0dd94b5036e52b42f7804100d214241b883650c4e201c165836b00b20134030805f045e05ac154800300da007202cc003296a06ec0348365036e10fc284862700b617bc1b88041100e0dac02c822f059652b400e816b055201b68468079209d01a60db8065808201762f785e30bd252d40e6404d822e000a023c8d9000501060d281a3037626a42848a0103fa08040e9403d8ba61c0a01cc2231ced00ce2698e2b0015003e2aa800a8007003c23f8039037a003c0d28003006606d412082448073000c01980390ffe00f401b804111fa13ea020c003006600e43ff800f034a06d41b894b50fd21d9c17482ad09d500f60018033001e06940da83690efd00e600792d9000500ce001800f13ea205ca5a91bf0dc206940da87e9087a0864439858d0b3218dc14182351c45006e10a88330192267200ac8b503e609ca007c01b001e011c0018b7b002a1f8c0198869007210045318b208073000c3cc800301ba39cc1a04033808e0054001879900360f347a9857702762dec2d685f3235a4fdc48088cb00662cc454281f3049a41d2019c0030f32006c1e680150fc6011c20c8577027646b447a92dd101e1e8c9de890111962dec0b780330072067c5918e67219a1bbc40640338fc610642bb813b235a23d496e880f0f4a1ea49de8901119623dc34c85f30b5a0f3400187990fe20194542941f0dfa25cc09989390ad6193c3c3892d12ee187200ac0030f32006c1e68f530aee04ec5bd800f008e2cf459f85ad0be646b447a801515ba510447895dd2baa00f437d80df16721ecc6958591094a1aa432b86b2802b15dc09d800f167a011c00d91ad11f6249c47a92dd00062dec59f8799187a00540198b2723b6288458b800b062a1c1c29888110e7e1f6403640338b5a09aa00dc00f0066006c2bb813b007a010456e9443167901068e482f115c900f60078adb164e0dfc5974021a64e05040b480228037000c61e80150066003c023803d165e2cf457d87e305ca22ac010801a807b00cc0238003187a049c00a8577027605c48d6890111961184184819105060c7ca908aee8067000c1dc80db006601040234039801e000c434819315cd00ce00183b901b615dc09d800f008e30f400a803310d22c8c57e91ad25d22872019c047144216c4007803300722c845768bd5235900e6023941f12a6255498e88cb235a287457d4033808e28840078b3d15e22c5c18e83a9056900a606e82290475003e95b8003807206940018033001e00a456d40398006003c0198adb026e011c01e8b272626040446188f52b222cbc8ec80fd220e2c52019c137008e0e94007803d0fb6107c72687ab01b24b14455894d07f60d1c203869900662b948ec857701fa04ec18e85f70b6203e456a4033826e011c01e80551cf900a609b92db0006011c01e80290806101c019847f164d00ce09d804700aa00f2014c13b0b6205e40018047007a019401c802900660e9409383a912fe2cc435687db23b22cbc62491c707f623c484f87830f0a1e42019c0390006011c975845d01fa230c8ec92fd165d00a601c85b102b600f4023868f005207040cb803326ea04cc45a40338006011c01e83a5126a2c52014c039005200ca01cc003008e1074ab0403382b600f42fb804708ba2504461872b1b7100a60238003074a291a009c7bf214d000e3d98047001e00f40018577077237dc09d80150bee00a457289a3002600cc84583a915f600e459e87dd082e0674989871510be22cc95883e507ce1fe41a3829b10e100e60d2835325023c5463c80fe8067004c6fb800f0052)))) (q (q (ReplayFast.packedGroup 6 0x3072026c011187215dc61991ad11ea4b747268b310772240446588f70d3216b43ed85f506a6300c49d8061143a0ddc5ef87810e8a101c624402f802251ac61c401b81a2018c0fd810700c607ec2bb80d100220194125801b1b264e7c6af401b81a2018c0fd80650496568c4a285b50006016c00885f3235a23d408093131ace006c01784072b664afc069892a805f034403181fb0b6a0ee48d688f70d3217cc00881ad0aee019412588f50202006c49d95930f66000c1c680670f021f4437785c7009a00ba033c00307c624e200dc01b000501963de800280c30dc4917405b81a200440e885f502ca000ca0987bd0159004602d801101fa15dc0b180e706fe02b2008c011000e11fa008c05b013207ec0ad8065000e092c001838d01fa16d4771867f236e2cc42bb87990022357c2f992f9032e06e4099872302fe0ea4035806118e10046003801f0a5200441a0402983e600a2032c0fd0f3202640fd89f50496016c0038dd9025204cc840872280b7001c1a7809903f615dc619816501fa46b447a92dd183a36849de88f525ba307477b8f0f0df6368460e805b01a216d447c933311ea4b7400387990fc6470c0c0813311d1016e4f6800707522f7c3cc805b042e4e9c4ba4061877207cc12e83290032099a02dc62b0c521a2c1078831165900be7f3802f22210166358800a8083023c00140398a8e002a01ac11b0005009612f802280231fec3c540078006034c003812f000e0864124823f1339001e04b801103fe004404b8007007208d40de81bb04b20dc400680250eba1d7c09e40258022025c00380ef1011004626680970022010401a818d0456178c4fb4011812e02ca003c003002214a400380c7004a02ac06993eb00de140a012c0590a52001c008800b024604b4008805b004901662948007018e0164091825b1132059a02cc0ab03aa1efc402400781a61bc40008059019214a400381e680bf1004006405b8f42214a02cc001002214a402c805b001a236400380d3024653d402f82710802290c92188fd0299017e99b84df2b5d016e08781b680b3068c01c8185024501460ef81e3024500462948059046a016c02881230022017c0308065099e163c36340658a52016402d8051024608d4008805f0b3a1b1a030c2350d5e06f202fc58d0b2e0892008c0590021016e02c852900b60146008805080b70164294805b0dd606f202dc0bf0245016629480070246034c4e5839880a308d412c825b09a501360958353035500ce0198401080e3592019c1cf080a06ba00cc67903c2085411d86c10caa0a72000c0d300021d74a4b800106621d740698337050d00066328331066e01440d5803b230601340008113117e00cc4ea86f511720062019c3370662014463281ab0076013408980010eb200ca026c24f0e961d643af818b0e2e0132028c05100b23c44198405980a20cc419b8059128618c202cc05106620cdc02c89b723d606ec33280ae80b30ae419840518662014419b88ff160e09fa028c1a518ca0cc419b8051140220dc73c809e80a30cc406994ce80673b3c27c8032809b1bd439a8019803204c201dc2790391006e01c801b01a63194026801d03e614240ef81b70c4e018402f94b503761f941b2836b045e019201cc0070a96002c00d81df01a631940868039037606dca5a85090652095c12d82470bc6189c0068f4d051a39841b2885318f206ac15489e501d100e6069800729ae152c10382d10b923d34429403783e60072019c0190015001e06980070063535c27e400781a6001c013d3eb036d001e01381f3000e006c06980370062046c4ac81ee80630af400d80d3027e0032003c02709da012c333800703be00c401b8219019217c4313803304b64c644298a411df100ce00d8c4a806307cc013c6f505a2034c00e401b83be034c28e86a70036377c00e401b83be147435380d327d6045400e400d8036009c00680310066044c04e4031803600c401d81bc8063034c013c03101663e5c013955080630d44013c00d0036009c018875f0eb200ca018c00d000600c40198039008b152c0054039801a01b2018c02700ce006a013cf3f008a003401c801b214200cc02c90a700da00c47ec9123230e06f41188051004e002c29f8209110e4622018c00b037a043429f805b0062235c42180752026400c1188e4480eb00c446b88432bfe0874075405b805a3e247ee8fb5009e08c410488871fc1016600680390066006c3a987672142011479f805b00b2462c8c88fe3224a46540a386408073006c01d80390035011600d89491ab2006c123800d01d60c143af80328073096c0754011802206f2006c0030036004400640258dea012c333825704b6201c3f380bb0d4100360068045009206ea006c00d0aee009401c854b01a613fc9f5878b045623f4091403990a6125c091862101a60e62012c577001a009442980d306a100962a9808a80274fac2b881b8801b003427c8f4c801b029c27c865f0072214c24b800d004a012427984ed030a002c00d8dc50246028c25b899f12ca26b416e826305120e0c2558189043a02d403a801302f60fb47c54075a22a0a7c7da401380ea40b420586510026452205ad02b21be0a84869403989e600e2029d47f213100e601c849100a6077c05b862680a700e40d181a512ba0684053849109f2006c02980bc8073) (ReplayFast.packedGroup 6 0x2e9c0278bc1000e029c00980dd010a2dcc242819f02e600cc0dc8bbb0ade157424a8050809f06fc01a800b003614c4a5b88f525ba06a45ce4035814200b2005c02d01324a0c04c84df058214840df801b003e2e9c03387b3006a027400584fd00b2041201ac09905824aa437d84df0a4217ec4df81bf0126023c5dd88f116e605b4991882a805b2ee401a802d016201ec5dd806f0ae900b65dc8705037e14b4016801b0a26013a016cbb9093614b401a8705037e4adc0168bc124fa254446e89270a1a4f1426d80dd01ce13f201acbb9090a15dc5dd807b006a02c203dc705037e006c478804f81962dca01ac705037e14b42d7849b00662f042fb8035003600b42e1927d129a253c4a88699274a249c2b4856b09724f143c081330d0e1a345968b7f079a005201ac52d00662f0438281bf11e2238ca5b8b73026623ec0cf89272b9222d2019c007256e004c06e801b16e6238c0cf885c80274adc00d8033000e037405392b7003606fc00993cf177657145dc4033837e14a4072804517721c14289402d937e06fc208842507e22dca00cc57718d900260bd806b08ae11542da91ad127223d496e80090022586c12a8c730f061f6c407927d05661ea435a8878801346b447b869911ea04042f9806b08ae11542da8309087e17fc00f831500324ec4ac9882d01be066c01a852900110066065803300322f62004c17b009e238c0168835001221f444488a1108e080c13b8349245a3eec7e88fd724663ed2038c0cb23b20284008803b03561c7c85887050e0e33c202ac055008e006a02ac055002205dc03181bf0196569c0ae4055819605742bb81db00c606fc000961b23b2030c00d85f7258e23d408080690076564c06f80e880330ee40f988c1041a014c49d801906aa0332029c0d100f5013607280710069003e00781308083001c071403f800e007c0178d228067057400f8c06804301b42d4401f8066007c6f280dd018a033c04d8020803f00fc00d8041083a15dc00f8bc114fe29ec6b083a50b6a0254063872301ae46b200fc0410aee006cb0d801f28862eea020c01b019600fc5b98c1f2c36007a01fc5770036032c019840701ba37940dd8133024a2dcc9708bba8067032c1be816b00a5006e00d81af00c62ef40198d1f0072000404b801c806731bc0d78063177a0ea40658c1b0aee0ee46ae908b0b6200cc06e801d0376000409980af0021006e06581af007e347c00d80d1008200e45de83d702d6114a020c01b01a200fc68f80cb183606bcb0d8d6500822ef402a8dae80830f5c084401b807e347c0d7800700663594006806b0082022c5de85b7003500fe0548033007e35940658c1b009a2ef40ad81af19ea47b4186868f002200040d59168815329d4054807d011205bc01180c501a207cc11d82150cea1b040608774815f4e1499988c72a0a33d2054c0a9007e3592054c1af005e037402dc0d103e6561400c88c0809b0f042e5804127e500feb0d800714ea06bc05b81f3177a00e468f80dd01a208ec33a80bc80730e94008803f083a013401c8133037606d406e81970636322201cc03923764e140cb9333036e231c75080dc807316ac2db80390c150136008801f007e0e942bb8d5d0b62013409993852666231c9858cf4809b004400f803f009a35940af841d0d1e03c41d2815f27a233d2026c00701ba10741d2815f037606dc099819727a246ec64485b7061200740458077007233d2014c0dd0376535c014403f803e032c0238c1a8053039c0f6860b09fe13f415b84dd0092027a00fc0290022013406e801f0b6a0e940af803f00b6107439192ef2a0a04cc0dc8197235233ca02dc0cb074a30648d6890111964c2c5fc403f8022013406e801f074a057c8db80ef002614a411c813326e500a6008804d01ba007c1d295911202232c98580cb00b62fe200fc011009a03740548011082601341d280cb00524cc400f81330a5202ba014c5b5074a00a401f84610a52231c9998493026602be0dc85ed015d00a61848029149d02a6b1380a90442031a054c011009a589c06e80cb0442589c20983a502f200fc23085290a6214bc46188c91862040498e84df09fa46b404980a8809b16d41d2815f000e0c6c063804d01de104c200893300d60032077c0cb183d0136017806b00990046065801081db0b0429040038232000a074c11f000501160228002801f003c001408b8116000a03ac0750005039e2a7800281cb14ec00140e1821a000a06dc1130005036608a800281a7043c00140898112000a068c329000501f603e8002819f033c00140c5818a000a065cc65000500060008002802b23bc00a40a98152071a064c00703d102ce05984e0818f107407940c18c7208b205fc18b021502f600382168027029c009403d807a092205bc007098500ce00380328087010c16440b5800e0812059c00704f902be05384fe8137001c04d40ad800e1732055c007133d029e00382288147001c216409f895a125a005c4cf00150276268800a813314d40054093891a002a047c4910015022e049800a80ff123c005407580fe002a037c5bb001501b6251800a80cf171c005405180a21da2030c00712c9016e20e812503624d1a026d5910b6a057c1d2883a80370e9400d402f880e003200dce4d02be1262008c1f9002206b4068805b0036018c0fd804d005e)) (q (ReplayFast.packedGroup 5 0x23400c80030206019c00bc0170e4e497200cce7309fe02e40248041019601d431e81ad0032002200ac049002900e606e86df065d00be7f3919f1f0e449c88880a522a900ae0158044804306ac01d80208057006c06e84f3039610aca5a82910c420374011c1bb00923d3404f4021a2223f9c80c919d00563e1a00fc1a5033e06aa00dc0dd03e6012c333801d1e9a25d4168809f008a4faa00cc1ab223500560aa809e8027077c05681ca801710fc005400f8ce61602005c0770106015c5064009801e002410e80cb001600740dd8133002601ac06c9283003600540be8f610752057200ac00f0012087400e801301b24a0c00d94d70aee17d42f980411ac1004e0078009043a007418485770196002c038805500360ea40098c19235a24040d993688027002c00483a9001e06ec099821d003a0c242bb82cd097610842f98cf2801f0024005801300ce01cc00780551e960ea43e58f3c8027037400380cf018a15dc00480cb003e002c0078055005e086403883a91a4629f460f8d6100361ecc0b786910772056c0118e2901220082007c0dd00120874069803d1986010c1934009803208641e68009000e1e6404380dd01a207cc10a823b0d82028c3fd85bf039900262bb8019012e002403e8015001e034403c400f8112025c007801301b2092446f812e8027025c07d80130067025c018401580fa025c0ef8a0c8013006404b8577008e006c00780cb00160154004803f005e05bc53e8c1f1ac2056c8d688f5020200540fa81f7013e00cc0268d5b2b1633e2019c00b0196307c0ad8097001e000400880b319f203940408d5a802b011c00d857700aa00bc6b091ad11ea040400580cb183e056c04b8219001e0054000801119f214c421080812b26356c06f84df01ca38dc27f8dc510fe148a00ac295064d002602a809700320f342bb80470036003c065801f00160344029805b03e609543438a49149a34746038015047600442f981330d9e12ec7b080091c4d003e00780b10035003e2ff80590116032c2bb83cd00aa014c003803f005e04d460f8d610f02117c2428131001e02640088d5b01aa33e200cc019008e006c2f9800b01962f6401c806b1ec204cc01940398016011c00d80cb17b200e406e801d00020044ad38c508073070c003802f18e500d612d8350803f032c00f804f02b9007e01a91d9003d00d601c8035009f002c02391b7003500e601c800a806b032c0ae4033812e06ea016c4df01d9004e32f809e8017018c009801b0aee2eec0df80cb235a23d45b9800b0022586c5e088f12bba1bec06f935d2bae2ee2009c293001706fc01684df001600d400d801f0a62) (q (ReplayFast.packedGroup 4 0x3bfc0eb4003812e06dc2f185e91ce652d400180370399000e04b8001296a0014065800301ce01a407080d9001606b40104005812e000400380a700564ae2001c001000600ac06e8005014e4ae2002c003000a002c06e80368017000401580dd05a24ae2002c0cb0002000c01580dd00d2039c022800501b2034423f81b7257217a42f18655058e094c007803b035a007c01740058006037402e89750007000403480e7000e000c00581ad0009002e3a6800d0cb6000c003800101ce01a40228529012e032c09c800b09e603242bd81a5001200ec20284011bca08dc0e3400b83a623f413785011bfa0062001c0030002036c034803501d5000e00080db00d2011432a80ab016a160412d81fe8003025c013809729ae000c0008097005213f2001c0970cbe00c2000c097000201fc0184001812e009c04b803100ca13b4049808f0006002c00080cb012e39cc0db81bb002a00ec2f485e3034202b401280bb00da21140d580be8007002c0008097004606dca6b93eb09fa1aec32f808f00c202ec00b8003005a01d438e8a0c802f006c2f480012462005c313862f0641008e04b803309be4f3c27e865f004500ce019800b00020d34014c097004500669c9809e8017025c005401581ba00ac27f865f019600a401c842b12ea11fc2f485e3002a) (ReplayFast.packedGroup 1 0x2011403480e50022025c0db94b5000a000c1378013000e0364506807d0039001e00480cb001a017c202819502b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33496 : (runProg 6 (evenMask 217) (s33496,get4 s33496 0) p33496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h63 h64 h78 h80 h87 h90 h94 h102 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3205 u110 110),Z7079,(R u1 Z3 1)⟩,⟨Z941,Z4268,Z941,Z941⟩,⟨Z1521,(R Z5230 u87 87),Z1521,Z1521⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6136 u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z175,Z3517,(R (R (R Z7342 u16 16) u64 64) u80 80),Z175⟩,⟨Z1076,Z4548,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5388,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),Z6386,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3764,(R Z7453 u94 94),(R Z351 u87 87)⟩,⟨Z1166,(R (R Z4799 u8 8) u87 87),Z1166,Z1166⟩,⟨(R (R u102 Z1994 102) u110 110),(R Z5549 u87 87),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u63 Z2792 63),Z6608,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4002 u8 8),(R Z7773 u94 94),(R Z588 u16 16)⟩,⟨Z1362,Z4942,Z1362,Z1362⟩,⟨(R u43 Z2214 43),Z5796,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,(R (R Z6855 u64 64) u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3308 124),(R (R Z7182 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z991,Z4344,Z991,Z991⟩,⟨Z1580,Z5268,Z1580,Z1580⟩,⟨(R u113 Z2507 113),(R (R Z6244 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3560,(R (R (R Z7366 u16 16) u80 80) u94 94),Z194⟩,⟨Z1102,Z4656,Z1102,Z1102⟩,⟨(R u107 Z1818 107),Z5447,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2663 124),Z6452,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z405 u80 80),Z3823,(R Z7530 u64 64),(R Z405 u80 80)⟩,⟨Z1223,(R (R Z4821 u8 8) u87 87),Z1223,Z1223⟩,⟨Z2044,Z5659,Z2044,Z2044⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6688 u64 64),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4028 u8 8),(R Z7832 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1413,(R Z4970 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2237 107),Z5976,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2991 90),Z6933,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R (R Z7303 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1007,(R Z4402 u87 87),Z1007,Z1007⟩,⟨Z1610,Z5317,Z1610,Z1610⟩,⟨(R u49 Z2523 49),(R (R Z6280 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3613,(R (R (R Z7387 u16 16) u64 64) u80 80),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1119,(R (R Z4737 u8 8) u87 87),Z1119,Z1119⟩,⟨Z1866,Z5469,Z1866,Z1866⟩,⟨(R u113 Z2714 113),(R Z6490 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3874,(R Z7599 u94 94),(R u90 Z488 90)⟩,⟨(R Z1251 u87 87),(R Z4857 u8 8),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2083,Z5703,Z2083,Z2083⟩,⟨(R Z2865 u64 64),(R (R Z6771 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4080,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u124 Z1448 124),Z5010,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2273 107),(R (R Z6040 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3090 124),Z6966,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R (R Z7325 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1031,Z4496,Z1031,Z1031⟩,⟨(R (R Z1650 u16 16) u64 64),Z5357,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6332,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z315,Z3707,Z7415,Z315⟩,⟨Z1149,(R Z4775 u8 8),Z1149,Z1149⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5522 u87 87),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u102 Z2768 102),(R Z6568 u64 64),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u43 Z525 43),(R Z3974 u8 8),(R Z7642 u64 64),(R u43 Z525 43)⟩,⟨(R u90 Z1336 90),(R Z4889 u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5741,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2883,(R Z6797 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4216,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1477,Z5206,Z1477,Z1477⟩,⟨(R u109 Z2320 109),Z6084,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7006 u94 94),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3210 u94 94) u110 110),Z7105,(R u1 Z18 1)⟩,⟨Z960,Z4296,Z960,Z960⟩,⟨(R (R Z1540 u14 14) u26 26),Z5248,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6156,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z179,Z3524,(R (R (R Z7352 u16 16) u64 64) u80 80),Z179⟩,⟨(R Z1089 u87 87),Z4574,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1755,Z5413,Z1755,Z1755⟩,⟨Z2634,Z6396,Z2634,Z2634⟩⟩,⟨⟨Z385,Z3773,(R Z7458 u94 94),Z385⟩,⟨Z1201,(R Z4804 u8 8),Z1201,Z1201⟩,⟨Z2006,(R Z5557 u87 87),Z2006,Z2006⟩,⟨Z2797,Z6624,Z2797,Z2797⟩⟩,⟨⟨Z606,(R Z4008 u8 8),(R Z7779 u94 94),Z606⟩,⟨Z1382,(R Z4952 u87 87),Z1382,Z1382⟩,⟨(R u43 Z2224 43),Z5807,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z6892 u94 94),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,Z7189,(R u1 Z37 1)⟩,⟨Z995,Z4350,Z995,Z995⟩,⟨Z1584,Z5279,Z1584,Z1584⟩,⟨(R u113 Z2511 113),(R (R Z6254 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3579,(R (R Z7370 u16 16) u80 80),(R u1 Z213 1)⟩,⟨Z1106,Z4678,Z1106,Z1106⟩,⟨(R u107 Z1830 107),Z5452,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2669 124),(R Z6460 u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R Z7556 u64 64),(R u65 Z437 65)⟩,⟨Z1239,(R Z4839 u8 8),Z1239,Z1239⟩,⟨Z2049,Z5667,Z2049,Z2049⟩,⟨Z2843,Z6696,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z660 109),(R Z4034 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1430,Z4992,Z1430,Z1430⟩,⟨(R u107 Z2241 107),Z5992,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u63 (R u43 Z3016 43) 63),Z6938,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,(R (R Z7309 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1017,Z4469,Z1017,Z1017⟩,⟨(R (R Z1622 u87 87) u127 127),Z5322,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2527 49),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3618,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u78 Z281 78)⟩,⟨Z1127,(R Z4742 u8 8),Z1127,Z1127⟩,⟨Z1877,Z5479,Z1877,Z1877⟩,⟨(R u113 Z2725 113),Z6504,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3880,(R Z7603 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1275 u26 26),(R Z4863 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u102 Z2087 102),Z5713,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2869,(R (R Z6776 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z764,Z4096,Z764,Z764⟩,⟨(R u124 (R u90 Z1452 90) 124),Z5024,(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨(R u107 Z2277 107),Z6052,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3096 124),(R Z6973 u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨Z139,Z3488,(R (R Z7329 u16 16) u80 80),Z139⟩,⟨Z1037,Z4517,Z1037,Z1037⟩,⟨Z1660,Z5363,Z1660,Z1660⟩,⟨Z2575,(R Z6346 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z323 u8 8),Z3719,Z7420,(R Z323 u8 8)⟩,⟨Z1153,(R Z4782 u8 8),Z1153,Z1153⟩,⟨(R u102 Z1972 102),(R Z5528 u87 87),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u102 Z2772 102),(R Z6580 u94 94),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u107 Z547 107),(R Z3982 u8 8),(R Z7652 u94 94),(R u107 Z547 107)⟩,⟨(R u90 Z1343 90),(R Z4896 u8 8),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2176,Z5754,Z2176,Z2176⟩,⟨Z2887,(R Z6809 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R Z904 u26 26),Z4232,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1492,Z5212,Z1492,Z1492⟩,⟨(R u109 Z2324 109),Z6094,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3141 109),Z7023,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7138 u94 94),(R u65 Z23 65)⟩,⟨Z982,Z4326,Z982,Z982⟩,⟨Z1572,Z5254,Z1572,Z1572⟩,⟨(R Z2486 u80 80),(R Z6198 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z185,Z3536,(R (R Z7357 u16 16) u80 80),Z185⟩,⟨(R Z1094 u87 87),Z4599,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u102 Z1770 102),(R Z5424 u87 87),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R Z2650 u60 60),(R Z6416 u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z392,Z3799,(R Z7467 u64 64),Z392⟩,⟨Z1206,(R Z4809 u8 8),Z1206,Z1206⟩,⟨(R Z2020 u47 47),(R Z5575 u87 87),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u63 Z2807 63),Z6658,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z615,(R Z4012 u8 8),(R (R Z7790 u64 64) u94 94),Z615⟩,⟨Z1391,Z4957,Z1391,Z1391⟩,⟨(R u107 Z2228 107),Z5853,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R (R Z6919 u16 16) u80 80),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3322,(R (R Z7294 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z999,Z4356,Z999,Z999⟩,⟨(R u63 Z1588 63),Z5296,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2515 113),(R (R Z6262 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3589,(R (R Z7374 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1110,Z4694,Z1110,Z1110⟩,⟨Z1849,Z5458,Z1849,Z1849⟩,⟨(R u124 Z2674 124),Z6470,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z455,Z3845,Z7572,Z455⟩,⟨Z1243,(R Z4845 u8 8),Z1243,Z1243⟩,⟨Z2066,Z5675,Z2066,Z2066⟩,⟨Z2850,(R Z6712 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z4043 u8 8),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R (R Z1439 u26 26) u60 60),Z4998,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u43 Z2246 43),Z6012,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6943,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R (R Z7316 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1021,Z4474,Z1021,Z1021⟩,⟨Z1626,(R Z5329 u87 87),Z1626,Z1626⟩,⟨(R u49 Z2531 49),Z6302,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3633,Z7399,(R u78 Z287 78)⟩,⟨Z1134,(R Z4747 u8 8),Z1134,Z1134⟩,⟨Z1885,Z5492,Z1885,Z1885⟩,⟨Z2743,(R Z6534 u94 94),Z2743,Z2743⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3884,Z7608,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1280,(R Z4870 u8 8),Z1280,Z1280⟩,⟨(R u102 Z2091 102),Z5720,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2875,Z6781,Z2875,Z2875⟩⟩,⟨⟨(R Z774 u80 80),Z4116,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1456,Z5047,Z1456,Z1456⟩,⟨(R u45 Z2301 45),Z6062,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3101 124),(R Z6983 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨Z156,Z3495,(R (R Z7333 u16 16) u80 80),Z156⟩,⟨Z1041,Z4528,Z1041,Z1041⟩,⟨(R (R Z1674 u80 80) u94 94),Z5369,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2591 49),Z6356,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z333,Z3737,Z7428,Z333⟩,⟨Z1157,(R Z4788 u8 8),Z1157,Z1157⟩,⟨(R u102 Z1979 102),(R Z5535 u87 87),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u102 Z2777 102),(R Z6588 u94 94),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u107 Z556 107),(R Z3988 u8 8),(R Z7657 u94 94),(R u107 Z556 107)⟩,⟨(R u90 Z1353 90),Z4925,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2201,Z5769,Z2201,Z2201⟩,⟨Z2892,(R Z6820 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R Z908 u26 26),Z4246,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1507,Z5217,Z1507,Z1507⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6108 u16 16) u80 80),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3158,Z7041,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3302 124),(R Z7151 u64 64),(R u65 Z27 65)⟩,⟨Z986,Z4330,Z986,Z986⟩,⟨(R u63 Z1576 63),Z5262,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2496 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z189,Z3547,(R (R (R Z7362 u16 16) u80 80) u94 94),Z189⟩,⟨Z1098,Z4606,Z1098,Z1098⟩,⟨Z1784,(R Z5429 u87 87),Z1784,Z1784⟩,⟨(R Z2654 u60 60),Z6436,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z401 u80 80),Z3813,Z7507,(R Z401 u80 80)⟩,⟨Z1214,(R (R Z4816 u8 8) u87 87),Z1214,Z1214⟩,⟨Z2032,Z5653,Z2032,Z2032⟩,⟨(R Z2834 u127 127),(R Z6670 u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4024 u8 8),Z7798,(R u45 Z631 45)⟩,⟨Z1408,Z4964,Z1408,Z1408⟩,⟨(R u107 Z2233 107),Z5960,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u90 Z2985 90) 124),(R (R Z6924 u16 16) u80 80),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,(R (R (R Z7298 u16 16) u80 80) u94 94),(R u65 Z62 65)⟩,⟨Z1003,(R Z4386 u87 87),Z1003,Z1003⟩,⟨(R u63 Z1592 63),Z5308,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2519 113),(R (R Z6272 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3599,(R (R Z7379 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1114,Z4716,Z1114,Z1114⟩,⟨Z1858,Z5464,Z1858,Z1858⟩,⟨(R u49 Z2694 49),Z6482,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3861,(R Z7577 u64 64),(R Z483 u26 26)⟩,⟨Z1247,(R Z4852 u8 8),Z1247,Z1247⟩,⟨(R u102 Z2078 102),Z5694,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2859,(R (R Z6766 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4068 u87 87),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u124 (R u90 Z1443 90) 124),Z5005,(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,⟨(R u107 Z2269 107),(R Z6028 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3079 124),Z6961,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R (R Z7321 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1027,Z4488,Z1027,Z1027⟩,⟨(R Z1646 u16 16),Z5352,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2551 113),(R Z6314 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3654,(R Z7410 u64 64),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1143 u94 94),(R (R Z4770 u8 8) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1889,Z5499,Z1889,Z1889⟩,⟨(R Z2759 u38 38),Z6554,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z512,(R Z3918 u87 87),Z7619,Z512⟩,⟨(R u90 Z1286 90),(R Z4883 u8 8),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5734,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2879,Z6789,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4206,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1466,Z5197,Z1466,Z1466⟩,⟨(R u45 Z2310 45),Z6070,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3105,(R Z7002 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z165,Z3501,(R (R Z7337 u16 16) u80 80),Z165⟩,⟨Z1064,Z4540,Z1064,Z1064⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5383,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6368 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3760,(R Z7433 u64 64),(R Z347 u87 87)⟩,⟨Z1161,(R Z4793 u8 8),Z1161,Z1161⟩,⟨(R u102 Z1988 102),(R Z5540 u87 87),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2782,(R Z6596 u94 94),Z2782,Z2782⟩⟩,⟨⟨Z565,(R (R Z3994 u8 8) u87 87),(R Z7684 u64 64),Z565⟩,⟨(R (R u90 Z1358 90) u94 94),Z4937,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2205,Z5777,Z2205,Z2205⟩,⟨(R u113 Z2928 113),Z6844,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z926 90),Z4256,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1514 u94 94),(R Z5224 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6124,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3182 u64 64),(R (R Z7060 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3207 u94 94) u110 110),(R Z7086 u94 94),(R u1 Z5 1)⟩,⟨Z957,Z4272,Z957,Z957⟩,⟨Z1523,(R Z5231 u87 87),Z1523,Z1523⟩,⟨(R (R Z2457 u16 16) u47 47),Z6140,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z176,Z3519,(R (R Z7343 u16 16) u80 80),Z176⟩,⟨Z1077,Z4554,Z1077,Z1077⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5406,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),Z6388,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3765,(R Z7455 u94 94),(R Z352 u87 87)⟩,⟨Z1167,(R Z4801 u8 8),Z1167,Z1167⟩,⟨(R (R u102 Z1995 102) u110 110),(R Z5553 u87 87),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2793,Z6612,Z2793,Z2793⟩⟩,⟨⟨(R Z590 u16 16),(R Z4003 u8 8),(R (R Z7775 u64 64) u94 94),(R Z590 u16 16)⟩,⟨Z1365,Z4943,Z1365,Z1365⟩,⟨(R u43 Z2218 43),Z5797,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2952,Z6856,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3309 124),(R (R Z7183 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z992,Z4346,Z992,Z992⟩,⟨(R u63 Z1581 63),Z5273,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2508 113),(R (R Z6246 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R (R (R Z7367 u16 16) u80 80) u94 94),(R u1 Z195 1)⟩,⟨Z1103,Z4660,Z1103,Z1103⟩,⟨(R u107 Z1819 107),Z5448,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2664,Z6454,Z2664,Z2664⟩⟩,⟨⟨Z406,Z3825,(R Z7532 u94 94),Z406⟩,⟨(R Z1224 u8 8),(R (R Z4822 u8 8) u87 87),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2046,Z5661,Z2046,Z2046⟩,⟨(R (R Z2839 u87 87) u127 127),Z6690,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4030 u8 8),(R Z7841 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1418,(R Z4974 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2238 107),Z5980,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,Z6934,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z1008,(R Z4404 u87 87),Z1008,Z1008⟩,⟨(R Z1619 u87 87),Z5318,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2524 49),(R (R Z6282 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),Z3614,(R (R Z7388 u16 16) u80 80),(R (R (R Z273 u8 8) u14 14) u38 38)⟩,⟨Z1122,(R Z4739 u8 8),Z1122,Z1122⟩,⟨Z1873,Z5471,Z1873,Z1873⟩,⟨(R u113 Z2718 113),(R Z6492 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3875,(R Z7600 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1252 u87 87),(R Z4859 u8 8),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2084,Z5708,Z2084,Z2084⟩,⟨(R Z2866 u64 64),(R (R Z6773 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4084,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u124 Z1449 124),Z5012,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6042,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3091 124),Z6967,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,(R (R Z7326 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1033,Z4508,Z1033,Z1033⟩,⟨(R (R Z1651 u16 16) u64 64),Z5358,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6334,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z317,Z3708,Z7417,Z317⟩,⟨Z1150,(R Z4778 u8 8),Z1150,Z1150⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5523 u87 87),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2769,(R Z6572 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u43 Z531 43),(R Z3975 u8 8),(R Z7643 u94 94),(R u43 Z531 43)⟩,⟨(R u90 Z1337 90),(R Z4890 u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5743,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2884,Z6801,Z2884,Z2884⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4218,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1488,(R Z5208 u87 87),Z1488,Z1488⟩,⟨(R u109 Z2321 109),Z6086,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7008 u64 64) u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3229 63),Z7111,(R u65 Z19 65)⟩,⟨Z962,Z4321,Z962,Z962⟩,⟨(R Z1541 u26 26),Z5249,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6160,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z180,Z3525,(R (R (R Z7353 u16 16) u80 80) u94 94),Z180⟩,⟨(R Z1090 u87 87),Z4582,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1756 u38 38),(R Z5419 u87 87),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2640,(R Z6400 u64 64),Z2640,Z2640⟩⟩,⟨⟨Z386,Z3774,(R (R Z7460 u64 64) u94 94),Z386⟩,⟨Z1202,(R Z4806 u8 8),Z1202,Z1202⟩,⟨Z2012,(R Z5567 u87 87),Z2012,Z2012⟩,⟨(R u63 Z2801 63),(R Z6628 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4009 u8 8),(R (R Z7781 u64 64) u94 94),(R Z612 u80 80)⟩,⟨Z1383,Z4954,Z1383,Z1383⟩,⟨(R (R u43 Z2225 43) u47 47),Z5812,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z2971 u26 26),(R Z6908 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R Z7193 u94 94),(R u1 Z38 1)⟩,⟨Z996,Z4351,Z996,Z996⟩,⟨(R u63 Z1585 63),Z5280,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2512 113),(R (R Z6256 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3581,(R (R Z7371 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1107,Z4680,Z1107,Z1107⟩,⟨Z1833,Z5454,Z1833,Z1833⟩,⟨(R u124 Z2671 124),Z6464,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3831,Z7568,(R u65 Z440 65)⟩,⟨Z1240,(R Z4840 u8 8),Z1240,Z1240⟩,⟨Z2054,Z5668,Z2054,Z2054⟩,⟨Z2844,(R Z6698 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u109 Z663 109),(R Z4035 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1434 u26 26),Z4993,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2242,(R Z5994 u94 94),Z2242,Z2242⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6940,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,(R (R Z7310 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1018,Z4470,Z1018,Z1018⟩,⟨(R (R Z1623 u87 87) u127 127),Z5323,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2528 49),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z3619,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u102 (R u78 Z282 78) 102)⟩,⟨Z1128,(R Z4744 u8 8),Z1128,Z1128⟩,⟨Z1879,Z5488,Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z6516,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3881,(R (R Z7604 u64 64) u94 94),(R u78 Z498 78)⟩,⟨(R Z1276 u26 26),(R Z4864 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u102 Z2088 102),Z5715,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2870,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z767,Z4100,Z767,Z767⟩,⟨(R u90 Z1453 90),Z5027,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6054,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3097 124),Z6974,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨Z141,Z3489,(R (R Z7330 u16 16) u80 80),Z141⟩,⟨Z1038,Z4518,Z1038,Z1038⟩,⟨Z1669,Z5364,Z1669,Z1669⟩,⟨(R u49 Z2576 49),(R Z6348 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z3722,(R Z7422 u64 64),Z328⟩,⟨Z1154,(R Z4784 u8 8),Z1154,Z1154⟩,⟨(R u102 Z1973 102),(R Z5530 u87 87),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2774 102),(R Z6582 u94 94),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u107 Z548 107),(R Z3983 u8 8),(R Z7654 u94 94),(R u107 Z548 107)⟩,⟨(R u90 Z1347 90),(R Z4899 u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2177,Z5755,Z2177,Z2177⟩,⟨Z2888,Z6810,Z2888,Z2888⟩⟩,⟨⟨(R Z905 u26 26),Z4236,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1503,Z5213,Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z6096,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3150 109),(R Z7026 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7140 u94 94),(R u65 Z24 65)⟩,⟨(R Z983 u87 87),Z4327,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1573,Z5256,Z1573,Z1573⟩,⟨(R u49 Z2490 49),Z6204,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z186,Z3540,(R (R Z7358 u16 16) u80 80),Z186⟩,⟨Z1095,Z4600,Z1095,Z1095⟩,⟨Z1772,(R Z5425 u87 87),Z1772,Z1772⟩,⟨Z2651,Z6420,Z2651,Z2651⟩⟩,⟨⟨Z395,Z3800,(R Z7485 u64 64),Z395⟩,⟨Z1208,(R Z4811 u8 8),Z1208,Z1208⟩,⟨(R Z2021 u47 47),(R Z5577 u87 87),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2810,Z6660,Z2810,Z2810⟩⟩,⟨⟨(R Z616 u80 80),(R Z4015 u8 8),(R (R Z7793 u64 64) u94 94),(R Z616 u80 80)⟩,⟨Z1397,Z4959,Z1397,Z1397⟩,⟨(R u107 Z2229 107),Z5858,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2979 90),(R (R Z6920 u16 16) u80 80),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R (R Z7295 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1000,(R Z4376 u87 87),Z1000,Z1000⟩,⟨Z1589,Z5299,Z1589,Z1589⟩,⟨(R u113 Z2516 113),(R (R Z6264 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3591,(R (R Z7375 u16 16) u80 80),(R u65 Z231 65)⟩,⟨Z1111,Z4695,Z1111,Z1111⟩,⟨Z1850,Z5459,Z1850,Z1850⟩,⟨Z2677,Z6476,Z2677,Z2677⟩⟩,⟨⟨Z459,Z3847,Z7573,Z459⟩,⟨Z1244,(R Z4847 u8 8),Z1244,Z1244⟩,⟨(R (R Z2072 u8 8) u38 38),Z5678,(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,⟨Z2852,(R (R Z6715 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R Z4044 u8 8),(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u90 Z1440 90),Z5000,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2247 43),Z6014,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6945 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3418,(R (R Z7317 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1022,Z4477,Z1022,Z1022⟩,⟨Z1627,(R Z5331 u87 87),Z1627,Z1627⟩,⟨(R u49 Z2532 49),Z6304,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3637,(R Z7402 u94 94),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1137,(R Z4749 u8 8),Z1137,Z1137⟩,⟨Z1886,Z5494,Z1886,Z1886⟩,⟨Z2749,(R Z6536 u94 94),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z503 78),Z3885,Z7609,(R u78 Z503 78)⟩,⟨(R u90 Z1281 90),(R Z4871 u8 8),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2093,Z5721,Z2093,Z2093⟩,⟨Z2876,Z6783,Z2876,Z2876⟩⟩,⟨⟨(R Z775 u80 80),Z4194,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u124 Z1457 124),Z5193,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2306 45),Z6064,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3102 124),(R Z6992 u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z161,Z3496,(R (R (R Z7334 u16 16) u80 80) u94 94),Z161⟩,⟨Z1042,Z4532,Z1042,Z1042⟩,⟨(R (R Z1675 u80 80) u94 94),Z5371,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2602 113),Z6360,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z335,Z3756,Z7429,Z335⟩,⟨Z1158,(R Z4789 u8 8),Z1158,Z1158⟩,⟨(R u102 Z1981 102),(R Z5536 u87 87),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2778,(R Z6590 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u107 Z557 107),(R Z3990 u8 8),(R (R Z7659 u64 64) u94 94),(R u107 Z557 107)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4926,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2202 u110 110),Z5770,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2893,Z6824,Z2893,Z2893⟩⟩,⟨⟨(R u90 Z920 90),Z4248,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1509,Z5218,Z1509,Z1509⟩,⟨(R u45 Z2330 45),Z6112,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3176,(R Z7044 u94 94),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3303 124),(R (R Z7175 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z988 u87 87),Z4331,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1577,Z5263,Z1577,Z1577⟩,⟨(R u49 Z2499 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z190,Z3551,(R (R (R Z7363 u16 16) u80 80) u94 94),Z190⟩,⟨Z1099,Z4614,Z1099,Z1099⟩,⟨(R u43 Z1789 43),Z5443,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2659 124),Z6440,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z402,Z3814,(R Z7511 u64 64),Z402⟩,⟨Z1216,(R (R Z4817 u8 8) u87 87),Z1216,Z1216⟩,⟨Z2035,Z5654,Z2035,Z2035⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6672 u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4025 u8 8),Z7803,(R u45 Z633 45)⟩,⟨Z1409,(R Z4967 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2234 107),(R (R Z5966 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u90 Z2987 90) 124),(R (R Z6927 u16 16) u80 80),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R (R Z7299 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1004,(R Z4388 u87 87),Z1004,Z1004⟩,⟨Z1599,(R Z5313 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2520 113),(R (R Z6274 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z244,Z3601,(R (R (R Z7382 u16 16) u64 64) u80 80),Z244⟩,⟨Z1115,(R Z4734 u8 8),Z1115,Z1115⟩,⟨Z1859,Z5466,Z1859,Z1859⟩,⟨(R u113 Z2708 113),Z6484,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3866,(R Z7588 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1248 u87 87),(R Z4853 u8 8),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u102 Z2079 102),Z5696,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R Z2861 u64 64),(R (R Z6767 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),Z4074,(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨Z1445,Z5006,Z1445,Z1445⟩,⟨(R u107 Z2270 107),Z6032,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3083 124),(R Z6962 u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,(R (R Z7322 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1028,Z4490,Z1028,Z1028⟩,⟨(R Z1647 u64 64),Z5353,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2552 113),(R Z6316 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3680,Z7411,(R u102 Z292 102)⟩,⟨(R Z1145 u94 94),(R Z4772 u8 8),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1890,Z5501,Z1890,Z1890⟩,⟨Z2762,Z6556,Z2762,Z2762⟩⟩,⟨⟨(R u43 Z519 43),Z3926,(R Z7622 u64 64),(R u43 Z519 43)⟩,⟨(R u90 Z1287 90),(R Z4884 u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5736,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2880,(R Z6792 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4208,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1467,Z5198,Z1467,Z1467⟩,⟨(R u45 Z2311 45),Z6072,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7003 u94 94),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩⟩,⟨⟨⟨Z172,Z3503,(R (R Z7338 u16 16) u80 80),Z172⟩,⟨Z1065,Z4545,Z1065,Z1065⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5384,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2612 113),Z6372,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z348,Z3761,(R Z7444 u94 94),Z348⟩,⟨Z1162,(R Z4794 u8 8),Z1162,Z1162⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z5542 u87 87),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2787,(R (R Z6598 u64 64) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z579,(R (R Z3995 u8 8) u87 87),(R Z7737 u94 94),Z579⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4938 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2206 u110 110),Z5779,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2934 113),(R Z6849 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4258 u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1515 u94 94),(R Z5225 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6128,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3186,(R (R Z7063 u16 16) u80 80),Z3186,Z3186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3208 u94 94) u110 110),Z7100,(R u1 Z9 1)⟩,⟨Z958,Z4277,Z958,Z958⟩,⟨Z1528,(R Z5233 u87 87),Z1528,Z1528⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6148,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z177,Z3521,(R (R (R Z7344 u16 16) u80 80) u94 94),Z177⟩,⟨Z1078,Z4564,Z1078,Z1078⟩,⟨Z1731,Z5408,Z1731,Z1731⟩,⟨Z2626,Z6392,Z2626,Z2626⟩⟩,⟨⟨Z380,Z3767,(R Z7456 u94 94),Z380⟩,⟨Z1168,(R Z4802 u8 8),Z1168,Z1168⟩,⟨Z1996,(R Z5554 u87 87),Z1996,Z1996⟩,⟨(R u63 Z2795 63),Z6616,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4004 u8 8),(R Z7776 u94 94),(R Z591 u16 16)⟩,⟨Z1371,Z4948,Z1371,Z1371⟩,⟨(R u43 Z2222 43),Z5803,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2963,Z6858,Z2963,Z2963⟩⟩⟩,⟨⟨⟨Z35,Z3310,(R (R Z7184 u16 16) u80 80),Z35⟩,⟨Z993,Z4348,Z993,Z993⟩,⟨(R u63 Z1582 63),Z5275,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2509 113),(R (R Z6248 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,(R (R (R Z7368 u16 16) u80 80) u94 94),(R u1 Z200 1)⟩,⟨Z1104,Z4668,Z1104,Z1104⟩,⟨(R u107 Z1827 107),Z5449,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2665 124),Z6456,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R (R Z7538 u64 64) u94 94),(R u1 Z414 1)⟩,⟨(R Z1227 u8 8),(R (R Z4824 u8 8) u87 87),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2047,Z5663,Z2047,Z2047⟩,⟨Z2840,Z6692,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4031 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1419,(R Z4977 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2239 107),Z5984,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z6936,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,(R (R Z7307 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1009,(R Z4406 u87 87),Z1009,Z1009⟩,⟨(R (R Z1620 u87 87) u127 127),Z5320,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2525 49),(R (R Z6284 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3615,(R (R Z7389 u16 16) u80 80),(R u78 Z275 78)⟩,⟨Z1124,(R Z4740 u8 8),Z1124,Z1124⟩,⟨Z1875,Z5475,Z1875,Z1875⟩,⟨(R u113 Z2719 113),Z6496,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3878,(R Z7601 u94 94),(R u78 Z492 78)⟩,⟨Z1253,(R Z4861 u8 8),Z1253,Z1253⟩,⟨Z2085,Z5711,Z2085,Z2085⟩,⟨Z2867,(R (R Z6774 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4086,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u90 Z1450 90),Z5019,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2275 107),Z6044,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3093 124),Z6968,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,(R (R Z7327 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1034,Z4514,Z1034,Z1034⟩,⟨Z1656,Z5359,Z1656,Z1656⟩,⟨(R u113 Z2557 113),Z6336,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z318,Z3713,Z7418,Z318⟩,⟨Z1151,(R Z4779 u8 8),Z1151,Z1151⟩,⟨(R u109 Z1930 109),(R Z5526 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u102 Z2770 102),(R Z6574 u94 94),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u107 Z542 107),(R Z3976 u8 8),Z7648,(R u107 Z542 107)⟩,⟨(R u90 Z1341 90),(R Z4892 u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2155,Z5745,Z2155,Z2155⟩,⟨Z2885,Z6802,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4220,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1489,Z5210,Z1489,Z1489⟩,⟨(R u109 Z2322 109),Z6088,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3137 109),Z7012,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u63 (R Z3232 u47 47) 63) u64 64),Z7115,(R u65 Z20 65)⟩,⟨Z970,Z4323,Z970,Z970⟩,⟨(R (R Z1544 u14 14) u26 26),Z5252,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6168 u64 64),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z181,Z3527,(R (R Z7354 u16 16) u80 80),Z181⟩,⟨(R Z1091 u87 87),Z4597,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1768 102),(R Z5420 u87 87),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2647,Z6404,Z2647,Z2647⟩⟩,⟨⟨Z389,Z3793,Z7464,Z389⟩,⟨Z1203,(R Z4807 u8 8),Z1203,Z1203⟩,⟨(R Z2017 u47 47),(R Z5570 u87 87),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u63 Z2802 63),Z6640,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4010 u8 8),(R Z7782 u94 94),(R Z613 u80 80)⟩,⟨Z1385,Z4955,Z1385,Z1385⟩,⟨(R u107 Z2226 107),Z5839,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R (R Z6917 u16 16) u80 80),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,(R Z7218 u94 94),(R u1 Z39 1)⟩,⟨Z997,Z4352,Z997,Z997⟩,⟨Z1586,Z5281,Z1586,Z1586⟩,⟨(R u113 Z2513 113),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3582,(R (R Z7372 u16 16) u80 80),(R u65 Z225 65)⟩,⟨Z1108,Z4688,Z1108,Z1108⟩,⟨Z1837,Z5455,Z1837,Z1837⟩,⟨(R u124 Z2672 124),Z6466,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R Z7569 u94 94),(R u65 Z446 65)⟩,⟨Z1241,(R Z4843 u8 8),Z1241,Z1241⟩,⟨Z2055,Z5670,Z2055,Z2055⟩,⟨Z2846,(R Z6700 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u109 Z664 109),(R Z4036 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1435 u26 26) u60 60),Z4996,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u43 Z2243 43),(R Z5996 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3019 43),Z6941,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨Z88,Z3388,(R (R (R Z7311 u16 16) u80 80) u94 94),Z88⟩,⟨Z1019,Z4471,Z1019,Z1019⟩,⟨(R (R Z1624 u87 87) u127 127),Z5325,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2529 49),Z6296,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3620,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u102 Z283 102)⟩,⟨Z1131,(R Z4745 u8 8),Z1131,Z1131⟩,⟨Z1882,Z5489,Z1882,Z1882⟩,⟨Z2731,Z6518,Z2731,Z2731⟩⟩,⟨⟨(R u90 Z499 90),Z3882,Z7605,(R u90 Z499 90)⟩,⟨(R Z1278 u26 26),(R Z4866 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u102 Z2089 102),Z5718,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2871,Z6779,Z2871,Z2871⟩⟩,⟨⟨(R Z772 u80 80),Z4104,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u124 (R u90 Z1454 90) 124),Z5043,(R u124 (R u90 Z1454 90) 124),(R u124 (R u90 Z1454 90) 124)⟩,⟨(R u45 Z2299 45),Z6056,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3099 124),Z6978,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨Z149,Z3491,(R (R (R Z7331 u16 16) u64 64) u80 80),Z149⟩,⟨Z1039,Z4519,Z1039,Z1039⟩,⟨(R (R Z1672 u80 80) u94 94),Z5367,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2579 49),Z6352,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,Z3733,Z7424,Z330⟩,⟨Z1155,(R (R Z4785 u8 8) u87 87),Z1155,Z1155⟩,⟨(R u102 Z1975 102),(R Z5532 u87 87),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2775,(R Z6584 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u107 Z551 107),(R Z3984 u8 8),(R Z7655 u94 94),(R u107 Z551 107)⟩,⟨(R u90 Z1348 90),Z4921,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2178,Z5756,Z2178,Z2178⟩,⟨Z2889,(R Z6817 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z906,Z4238,Z906,Z906⟩,⟨Z1505,Z5215,Z1505,Z1505⟩,⟨(R u109 Z2326 109),(R Z6098 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3151 109),(R Z7033 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R Z3237 u47 47) 63),(R Z7143 u94 94),(R u65 Z25 65)⟩,⟨(R Z984 u87 87),Z4328,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1574,Z5258,Z1574,Z1574⟩,⟨(R u49 Z2491 49),Z6218,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z187,Z3545,(R (R Z7359 u16 16) u80 80),Z187⟩,⟨Z1096,Z4602,Z1096,Z1096⟩,⟨(R u102 Z1774 102),(R Z5426 u87 87),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R Z2652 u60 60),Z6428,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z398,Z3810,(R Z7492 u94 94),Z398⟩,⟨Z1210,(R (R Z4814 u8 8) u87 87),Z1210,Z1210⟩,⟨(R Z2022 u47 47),(R Z5579 u87 87),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2816,Z6662,Z2816,Z2816⟩⟩,⟨⟨(R Z617 u80 80),(R Z4016 u8 8),(R (R Z7795 u64 64) u94 94),(R Z617 u80 80)⟩,⟨Z1399,Z4960,Z1399,Z1399⟩,⟨(R u107 Z2230 107),Z5864,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2983 124),(R (R Z6922 u16 16) u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R (R Z7296 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1001,(R Z4380 u87 87),Z1001,Z1001⟩,⟨(R u63 Z1590 63),Z5301,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2517 113),(R (R Z6266 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨Z1112,Z4696,Z1112,Z1112⟩,⟨Z1853,Z5460,Z1853,Z1853⟩,⟨(R u49 Z2682 49),Z6478,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z463,Z3848,Z7574,Z463⟩,⟨Z1245,(R Z4849 u8 8),Z1245,Z1245⟩,⟨(R u102 Z2076 102),Z5688,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2853,(R Z6722 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4056,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R u90 Z1441 90),Z5002,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2249 43),Z6016,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3041 107),(R Z6950 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3432,(R (R (R Z7319 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z1025,Z4478,Z1025,Z1025⟩,⟨Z1630,(R Z5335 u87 87),Z1630,Z1630⟩,⟨(R u113 Z2549 113),Z6308,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3639,Z7406,(R u102 Z289 102)⟩,⟨Z1140,(R Z4768 u8 8),Z1140,Z1140⟩,⟨Z1887,Z5495,Z1887,Z1887⟩,⟨Z2756,Z6540,Z2756,Z2756⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3886,(R Z7611 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1283 90),(R Z4872 u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2094,Z5723,Z2094,Z2094⟩,⟨Z2877,(R Z6784 u94 94),Z2877,Z2877⟩⟩,⟨⟨Z776,Z4196,Z776,Z776⟩,⟨(R u124 Z1458 124),(R Z5194 u87 87),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2308 45),(R Z6066 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3103 124),Z6995,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3498,(R (R Z7335 u16 16) u80 80),(R Z162 u8 8)⟩,⟨Z1044,Z4534,Z1044,Z1044⟩,⟨(R (R Z1677 u80 80) u94 94),Z5373,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2603 113),Z6364,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z341,Z3758,Z7430,Z341⟩,⟨Z1159,(R Z4790 u8 8),Z1159,Z1159⟩,⟨(R u102 Z1982 102),(R Z5537 u87 87),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u102 Z2779 102),(R Z6592 u94 94),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u107 Z558 107),(R Z3992 u8 8),Z7663,(R u107 Z558 107)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4928,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2203 u110 110),Z5772,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u49 Z2902 49),(R Z6828 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u90 Z923 90),Z4253,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1510,Z5220,Z1510,Z1510⟩,⟨(R u45 Z2332 45),Z6116,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3179 u64 64),(R (R Z7055 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3305,(R (R (R Z7179 u16 16) u80 80) u94 94),(R u65 Z29 65)⟩,⟨Z989,Z4332,Z989,Z989⟩,⟨Z1578,Z5264,Z1578,Z1578⟩,⟨(R u49 Z2505 49),(R (R Z6240 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z192,Z3553,(R (R (R Z7364 u16 16) u80 80) u94 94),Z192⟩,⟨Z1100,Z4616,Z1100,Z1100⟩,⟨(R u43 Z1801 43),Z5444,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2661,(R Z6448 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R Z403 u80 80),Z3817,(R Z7522 u94 94),(R Z403 u80 80)⟩,⟨Z1219,(R (R Z4819 u8 8) u87 87),Z1219,Z1219⟩,⟨Z2041,Z5657,Z2041,Z2041⟩,⟨(R Z2836 u87 87),Z6676,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4026 u8 8),(R Z7811 u64 64),(R u45 Z634 45)⟩,⟨Z1410,(R Z4968 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2235 107),(R (R Z5968 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R (R Z6928 u16 16) u80 80),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R (R Z7301 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1005,(R Z4396 u87 87),Z1005,Z1005⟩,⟨Z1601,Z5315,Z1601,Z1601⟩,⟨(R u113 Z2521 113),(R (R Z6276 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3602,(R (R Z7383 u16 16) u80 80),Z247⟩,⟨Z1117,(R Z4735 u8 8),Z1117,Z1117⟩,⟨Z1862,Z5467,Z1862,Z1862⟩,⟨(R u113 Z2712 113),Z6486,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3868,Z7593,(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1249 u87 87),(R Z4854 u8 8),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2081,Z5698,Z2081,Z2081⟩,⟨(R Z2862 u64 64),(R (R Z6769 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z724,Z4076,Z724,Z724⟩,⟨(R u124 Z1446 124),Z5007,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6036,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3087 124),Z6963,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R (R (R Z7323 u16 16) u80 80) u94 94),(R u65 Z118 65)⟩,⟨Z1029,Z4492,Z1029,Z1029⟩,⟨(R (R Z1648 u16 16) u64 64),Z5354,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z6320,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3684,Z7413,(R u102 (R u78 Z293 78) 102)⟩,⟨(R Z1146 u94 94),(R Z4773 u8 8),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z1904 45),Z5504,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u102 Z2763 102),Z6560,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u43 Z521 43),Z3930,(R Z7626 u64 64),(R u43 Z521 43)⟩,⟨Z1306,(R Z4885 u8 8),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5738,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2881,Z6794,Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4212,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1468,Z5199,Z1468,Z1468⟩,⟨(R (R u45 Z2312 45) u47 47),Z6076,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u45 Z3115 45),(R Z7004 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z173,Z3505,(R (R Z7339 u16 16) u80 80),Z173⟩,⟨Z1067,Z4546,Z1067,Z1067⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5385,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2613 113),Z6380,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3762,Z7449,(R Z349 u87 87)⟩,⟨Z1163,(R Z4795 u8 8),Z1163,Z1163⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z5544 u87 87),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u63 Z2789 63),(R (R Z6600 u64 64) u94 94),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z3996 u8 8) u87 87),(R Z7762 u64 64),(R Z586 u16 16)⟩,⟨Z1360,Z4940,Z1360,Z1360⟩,⟨(R u43 Z2212 43),Z5781,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),(R Z6850 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z932,(R Z4260 u87 87),Z932,Z932⟩,⟨(R Z1516 u94 94),(R Z5226 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6132,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3189,(R (R Z7065 u16 16) u80 80),Z3189,Z3189⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3209 u94 94) u110 110),Z7104,(R u1 Z12 1)⟩,⟨Z959,Z4288,Z959,Z959⟩,⟨Z1534,Z5247,Z1534,Z1534⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6152,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z178,Z3522,(R (R Z7345 u16 16) u80 80),Z178⟩,⟨Z1088,Z4572,Z1088,Z1088⟩,⟨(R Z1754 u38 38),Z5410,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2628,Z6394,Z2628,Z2628⟩⟩,⟨⟨Z382,Z3769,(R Z7457 u94 94),Z382⟩,⟨Z1172,(R Z4803 u8 8),Z1172,Z1172⟩,⟨Z2003,(R Z5555 u87 87),Z2003,Z2003⟩,⟨(R u63 Z2796 63),Z6620,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z593,(R Z4007 u8 8),(R Z7777 u94 94),Z593⟩,⟨Z1381,Z4950,Z1381,Z1381⟩,⟨(R u43 Z2223 43),Z5805,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z6862 u64 64),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3314 u127 127),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z994,Z4349,Z994,Z994⟩,⟨Z1583,Z5278,Z1583,Z1583⟩,⟨(R u113 Z2510 113),(R (R Z6252 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3578,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u1 Z206 1)⟩,⟨Z1105,Z4676,Z1105,Z1105⟩,⟨(R u107 Z1828 107),Z5450,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2668 124),(R Z6458 u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3829,(R Z7545 u64 64),(R u65 Z434 65)⟩,⟨Z1238,(R Z4838 u8 8),Z1238,Z1238⟩,⟨Z2048,Z5666,Z2048,Z2048⟩,⟨Z2841,Z6694,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z659 109),(R Z4032 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1421,Z4991,Z1421,Z1421⟩,⟨(R u107 Z2240 107),Z5988,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3015 43),(R Z6937 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R (R Z7308 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1016,(R Z4408 u87 87),Z1016,Z1016⟩,⟨(R Z1621 u127 127),Z5321,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2526 49),(R (R Z6288 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3616,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u102 Z277 102)⟩,⟨Z1125,(R Z4741 u8 8),Z1125,Z1125⟩,⟨Z1876,Z5477,Z1876,Z1876⟩,⟨(R u113 Z2720 113),(R Z6498 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3879,(R Z7602 u94 94),(R u78 Z496 78)⟩,⟨Z1254,(R Z4862 u8 8),Z1254,Z1254⟩,⟨(R u102 Z2086 102),Z5712,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2868,(R (R Z6775 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z750 u47 47),Z4088,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u90 Z1451 90),Z5023,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6048,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3094 124),(R Z6970 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R (R Z7328 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1036,Z4516,Z1036,Z1036⟩,⟨Z1658,Z5361,Z1658,Z1658⟩,⟨(R u113 Z2558 113),Z6340,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3716,Z7419,Z320⟩,⟨Z1152,(R Z4780 u8 8),Z1152,Z1152⟩,⟨(R u109 Z1931 109),(R Z5527 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2771,(R Z6576 u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z545 107),(R Z3981 u8 8),(R Z7651 u64 64),(R u107 Z545 107)⟩,⟨(R u90 Z1342 90),(R Z4894 u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2175,Z5748,Z2175,Z2175⟩,⟨Z2886,(R Z6805 u64 64),Z2886,Z2886⟩⟩,⟨⟨Z883,Z4228,Z883,Z883⟩,⟨Z1490,Z5211,Z1490,Z1490⟩,⟨(R u109 Z2323 109),Z6092,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3139 109),(R Z7015 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7116,(R u65 Z21 65)⟩,⟨Z971,Z4325,Z971,Z971⟩,⟨(R (R Z1545 u14 14) u26 26),Z5253,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6188,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z184,Z3528,(R (R Z7356 u16 16) u80 80),Z184⟩,⟨Z1093,Z4598,Z1093,Z1093⟩,⟨(R u102 Z1769 102),(R Z5421 u87 87),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R Z2649 u60 60),Z6412,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z391,Z3794,Z7465,Z391⟩,⟨Z1205,(R Z4808 u8 8),Z1205,Z1205⟩,⟨(R Z2018 u47 47),(R Z5573 u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u63 Z2804 63),Z6656,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4011 u8 8),(R Z7783 u94 94),(R Z614 u80 80)⟩,⟨Z1386,Z4956,Z1386,Z1386⟩,⟨(R u107 Z2227 107),Z5843,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2973 124),(R (R Z6918 u16 16) u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,(R (R Z7293 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z998,Z4354,Z998,Z998⟩,⟨(R u63 Z1587 63),Z5283,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2514 113),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3585,(R (R Z7373 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1109,Z4693,Z1109,Z1109⟩,⟨Z1841,Z5457,Z1841,Z1841⟩,⟨Z2673,Z6468,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z449 65),Z3843,Z7570,(R u65 Z449 65)⟩,⟨Z1242,(R Z4844 u8 8),Z1242,Z1242⟩,⟨Z2057,Z5674,Z2057,Z2057⟩,⟨Z2847,(R Z6708 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z702 78),(R Z4042 u8 8),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1437 u26 26) u60 60),Z4997,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u43 Z2244 43),Z6000,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6942,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R (R Z7312 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1020,Z4472,Z1020,Z1020⟩,⟨Z1625,(R Z5328 u87 87),Z1625,Z1625⟩,⟨(R u49 Z2530 49),Z6300,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3632,Z7398,(R u78 Z284 78)⟩,⟨Z1133,(R Z4746 u8 8),Z1133,Z1133⟩,⟨Z1884,Z5490,Z1884,Z1884⟩,⟨Z2734,Z6524,Z2734,Z2734⟩⟩,⟨⟨(R u90 Z501 90),Z3883,Z7607,(R u90 Z501 90)⟩,⟨(R Z1279 u26 26),(R Z4869 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u102 Z2090 102),Z5719,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2873,Z6780,Z2873,Z2873⟩⟩,⟨⟨(R Z773 u80 80),Z4108,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 (R u90 Z1455 90) 124),Z5045,(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨(R u45 Z2300 45),Z6060,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3100 124),(R Z6981 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z150,Z3493,(R (R Z7332 u16 16) u80 80),Z150⟩,⟨Z1040,Z4520,Z1040,Z1040⟩,⟨(R Z1673 u94 94),Z5368,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2588 49),Z6354,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z3735,(R Z7425 u94 94),Z331⟩,⟨Z1156,(R Z4787 u8 8),Z1156,Z1156⟩,⟨(R u102 Z1976 102),(R Z5533 u87 87),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u102 Z2776 102),(R Z6586 u94 94),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u107 Z554 107),(R Z3986 u8 8),(R Z7656 u94 94),(R u107 Z554 107)⟩,⟨(R u90 Z1349 90),Z4922,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2196,Z5757,Z2196,Z2196⟩,⟨Z2891,Z6819,Z2891,Z2891⟩⟩,⟨⟨(R Z907 u26 26),Z4240,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1506,Z5216,Z1506,Z1506⟩,⟨(R u109 Z2327 109),(R Z6100 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3153 u127 127),Z7040,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3301 124),Z7149,(R u65 Z26 65)⟩,⟨(R Z985 u87 87),Z4329,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1575,Z5259,Z1575,Z1575⟩,⟨(R u49 Z2495 49),Z6220,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z188,Z3546,(R (R (R Z7361 u16 16) u64 64) u80 80),Z188⟩,⟨Z1097,Z4604,Z1097,Z1097⟩,⟨Z1781,(R Z5427 u87 87),Z1781,Z1781⟩,⟨(R Z2653 u60 60),Z6432,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z400 u80 80),Z3811,Z7504,(R Z400 u80 80)⟩,⟨Z1212,(R (R Z4815 u8 8) u87 87),Z1212,Z1212⟩,⟨Z2029,(R Z5582 u87 87),Z2029,Z2029⟩,⟨Z2819,Z6664,Z2819,Z2819⟩⟩,⟨⟨Z618,(R Z4023 u8 8),Z7797,Z618⟩,⟨Z1407,Z4961,Z1407,Z1407⟩,⟨(R u107 Z2232 107),Z5956,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2984 124),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R (R Z7297 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1002,(R Z4385 u87 87),Z1002,Z1002⟩,⟨(R u63 Z1591 63),Z5303,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2518 113),(R (R Z6270 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3598,(R (R Z7377 u16 16) u80 80),(R u65 Z237 65)⟩,⟨Z1113,Z4704,Z1113,Z1113⟩,⟨Z1856,Z5462,Z1856,Z1856⟩,⟨(R u49 Z2688 49),Z6480,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z474,Z3854,Z7575,Z474⟩,⟨Z1246,(R Z4850 u8 8),Z1246,Z1246⟩,⟨(R u102 Z2077 102),Z5693,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2856,(R (R Z6748 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),Z4064,(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨(R u90 Z1442 90),Z5003,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2251 43),Z6020,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3045 107),Z6959,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,(R (R Z7320 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1026,Z4479,Z1026,Z1026⟩,⟨Z1636,(R Z5338 u87 87),Z1636,Z1636⟩,⟨(R u113 Z2550 113),Z6312,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3641,Z7407,(R u78 Z290 78)⟩,⟨(R Z1142 u94 94),(R Z4769 u8 8),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1888,Z5497,Z1888,Z1888⟩,⟨(R Z2757 u38 38),Z6552,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u90 Z505 90),(R Z3895 u8 8),(R Z7617 u64 64),(R u90 Z505 90)⟩,⟨(R u90 Z1284 90),(R Z4874 u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2100,Z5733,Z2100,Z2100⟩,⟨Z2878,Z6788,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4200 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1459 124),Z5196,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2309 45),(R Z6068 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3104 124),(R Z7001 u94 94),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3500,(R (R Z7336 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1063,Z4536,Z1063,Z1063⟩,⟨Z1678,Z5377,Z1678,Z1678⟩,⟨(R u113 Z2604 113),(R Z6366 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z344,Z3759,Z7431,Z344⟩,⟨Z1160,(R Z4792 u8 8),Z1160,Z1160⟩,⟨(R u102 Z1985 102),(R Z5538 u87 87),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u102 Z2780 102),(R Z6594 u94 94),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z559,(R (R Z3993 u8 8) u87 87),(R Z7666 u64 64),Z559⟩,⟨(R (R u90 Z1356 90) u94 94),Z4933,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2204 u110 110),Z5775,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2924 113),(R Z6839 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u90 Z924 90),Z4254,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1513 u94 94),(R Z5223 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2335 45),Z6120,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),(R (R Z7056 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u124 Z3307 124),(R (R Z7180 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z990,Z4342,Z990,Z990⟩,⟨(R u63 Z1579 63),Z5266,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2506 113),(R (R Z6242 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z193,Z3557,(R (R (R Z7365 u16 16) u80 80) u94 94),Z193⟩,⟨Z1101,Z4652,Z1101,Z1101⟩,⟨(R u107 Z1815 107),Z5445,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2662 124),Z6450,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z404 u80 80),Z3820,Z7527,(R Z404 u80 80)⟩,⟨(R Z1222 u8 8),(R (R Z4820 u8 8) u87 87),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2043,Z5658,Z2043,Z2043⟩,⟨(R (R Z2837 u87 87) u127 127),Z6680,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4027 u8 8),(R Z7816 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1411,(R Z4969 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2236 107),Z5972,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2990 90),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,(R (R Z7302 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1006,(R Z4400 u87 87),Z1006,Z1006⟩,⟨Z1604,Z5316,Z1604,Z1604⟩,⟨Z2522,(R (R Z6278 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3603,(R (R Z7384 u16 16) u80 80),(R (R Z268 u8 8) u14 14)⟩,⟨Z1118,(R Z4736 u8 8),Z1118,Z1118⟩,⟨Z1863,Z5468,Z1863,Z1863⟩,⟨(R u113 Z2713 113),Z6488,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3873,(R Z7597 u94 94),(R u78 Z486 78)⟩,⟨(R Z1250 u87 87),(R Z4855 u8 8),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2082,Z5700,Z2082,Z2082⟩,⟨(R Z2864 u64 64),(R (R (R Z6770 u16 16) u80 80) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4078,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1447,Z5008,Z1447,Z1447⟩,⟨(R u107 Z2272 107),(R (R Z6038 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3089 124),Z6965,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,(R (R Z7324 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1030,Z4494,Z1030,Z1030⟩,⟨(R (R Z1649 u16 16) u64 64),Z5356,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6328,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3690,(R Z7414 u94 94),Z300⟩,⟨(R Z1147 u94 94),(R Z4774 u8 8),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5521 u87 87),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2764,Z6564,Z2764,Z2764⟩⟩,⟨⟨(R u43 Z522 43),(R Z3973 u8 8),(R Z7629 u64 64),(R u43 Z522 43)⟩,⟨(R u90 Z1335 90),(R Z4887 u8 8),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5739,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2882,Z6796,Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4214,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1471,Z5204,Z1471,Z1471⟩,⟨(R u109 Z2319 109),Z6080,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7005 u94 94),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩⟩,⟨⟨⟨Z174,Z3506,(R (R Z7340 u16 16) u80 80),Z174⟩,⟨Z1068,Z4547,Z1068,Z1068⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5386,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),Z6384,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3763,(R Z7452 u64 64),(R Z350 u87 87)⟩,⟨Z1164,(R Z4797 u8 8),Z1164,Z1164⟩,⟨(R (R u102 Z1993 102) u110 110),(R Z5547 u87 87),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2790,Z6604,Z2790,Z2790⟩⟩,⟨⟨(R Z587 u16 16),(R Z4001 u8 8),(R Z7772 u94 94),(R Z587 u16 16)⟩,⟨Z1361,Z4941,Z1361,Z1361⟩,⟨(R u43 Z2213 43),Z5784,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,(R Z6851 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z936,Z4266,Z936,Z936⟩,⟨(R Z1517 u94 94),(R Z5228 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2435,(R Z6134 u94 94),Z2435,Z2435⟩,⟨Z3195,(R (R (R Z7067 u16 16) u64 64) u80 80),Z3195,Z3195⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33496 ok33496)
