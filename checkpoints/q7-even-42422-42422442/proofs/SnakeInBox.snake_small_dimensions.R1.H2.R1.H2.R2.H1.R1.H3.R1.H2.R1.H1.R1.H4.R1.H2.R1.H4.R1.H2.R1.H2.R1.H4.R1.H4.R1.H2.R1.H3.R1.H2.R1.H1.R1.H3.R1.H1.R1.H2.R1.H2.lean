import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s20726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155503644696) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 139652204838996) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 6936741461720796839950) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8121131065)) (node (node (lf 11342651529) (lf 1116998268757737500) (lf 11342651529) (lf 11342651529)) (node (lf 91277957943850287122169894) (lf 116007872364556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16711885013) (lf 127554087092272) (lf 16711885013) (lf 16711885013)) (lf 3375385)) (node (node (lf 1237015) (lf 105564391079976) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 116011093688376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 7674692302657953431590) (lf 1925315) (lf 1925315)) (lf 3473751)) (node (node (lf 303139) (lf 954863182198259758) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 87970325921804) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 1071964470836232240) (lf 15906676909) (lf 15906676909)) (lf 1597516))) (node (node (node (lf 1335443) (lf 9150512885654113337368) (lf 1335443) (lf 1335443)) (node (lf 33538124898341) (lf 9371900852629469298742) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206729) (lf 1044923084413141012) (lf 15101206729) (lf 15101206729)) (lf 17114816755)) (node (node (lf 13624500363) (lf 7822194193255813709854) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 116009886548010) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810635) (lf 7674593222366639472676) (lf 1810635) (lf 1810635)) (lf 3227941)) (node (node (lf 10330573011789929414664) (lf 9150593959243499175976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211759) (lf 6936642379230459625480) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443613413) (lf 8707664936990316838954) (lf 16443613413) (lf 16443613413)) (lf 3342709)) (node (node (lf 1026915284316102818) (lf 136347495530542) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893165191) (lf 8781397853597086302220) (lf 13893165191) (lf 13893165191)) (node (lf 909421) (lf 1062953972912341048) (lf 909421) (lf 909421)) (lf 1008913531397734458))) (node (node (node (lf 10000375941) (lf 1144006672784883740) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 927847081589702720) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9003002017000365523092) (lf 1062930883168043028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134156258083004)) (node (node (lf 927828394254614662) (lf 139648580960286) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1107989974220161174) (lf 116009617195046) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820701) (lf 1044925280483147812) (lf 6241820701) (lf 6241820701)) (lf 3424567)) (node (node (lf 837756402512576650) (lf 7822239236948668891180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405495) (lf 8560054936911655288840) (lf 106115691405495) (lf 106115691405495)) (node (lf 15503777959) (lf 8560172049193664806954) (lf 15503777959) (lf 15503777959)) (lf 1335324)) (node (node (lf 8486322021408760414342) (lf 136351656640566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 1044912086343614476) (lf 128107668971721) (lf 128107668971721)) (lf 13577299093589848621104) (lf 83565970948120))) (node (node (node (lf 7305658333200028598407) (lf 13422362652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349391) (lf 9150539936938691559502) (lf 26941189349391) (lf 26941189349391)) (node (lf 2023623) (lf 846766900637040676) (lf 2023623) (lf 2023623)) (lf 8523620417)) (node (node (lf 1204243) (lf 1008893184392658974) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 1071972721200316458) (lf 34638576115755) (lf 34638576115755)) (node (lf 1013431976714764496) (lf 8707800041680603316260) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408201)) (node (node (lf 8191075032088930599054) (lf 9371873825534146887724) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 8781496930589865377800) (lf 1581121) (lf 1581121)) (node (lf 1049465172316979368) (lf 134148203675696) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 954857689941966892)) (node (node (lf 31338833158153) (lf 139650862661696) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 8707718963693170966540) (lf 44535388872717) (lf 44535388872717)) (lf 16443547861) (lf 7822194189957278826520)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822257240352062128152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 7084387493895012302902) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412365) (lf 1044913185855307790) (lf 53331750412365) (lf 53331750412365)) (lf 136905641238745)) (node (node (lf 1006739467) (lf 113254932774940) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 950362884863918092) (lf 3288719401) (lf 3288719401)) (node (lf 15101272217) (lf 103364830920760) (lf 15101272217) (lf 15101272217)) (lf 3391773)) (node (node (lf 10268893331) (lf 136350717116456) (lf 10268893331) (lf 10268893331)) (node (lf 33539064438813) (lf 127558314950712) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 7231979452087373643814) (lf 1597603) (lf 1597603)) (lf 3375457)) (node (node (lf 1351843) (lf 1008908577555300398) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 6272631652368769122316) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523735087) (lf 1071984262045827120) (lf 8523735087) (lf 8523735087)) (lf 15033983072))) (node (node (node (lf 872488965) (lf 9150593950447406153752) (lf 872488965) (lf 872488965)) (node (lf 59927477723179) (lf 8265042167208377647162) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728707) (lf 747678905225494548) (lf 1728707) (lf 1728707)) (lf 16846332141)) (node (node (lf 11610988683) (lf 900806791724908574) (lf 11610988683) (lf 11610988683)) (node (lf 34638441930803) (lf 1004393987374891044) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728715) (lf 765702100364902436) (lf 1728715) (lf 1728715)) (lf 3162407)) (node (node (lf 972865490711134356) (lf 954857684640055340) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823350956079) (lf 6936714436824497684488) (lf 69823350956079) (lf 69823350956079)) (node (lf 16443547813) (lf 1062942977796014122) (lf 16443547813) (lf 16443547813)) (lf 3219847)) (node (node (lf 1368103) (lf 1117005965339246638) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 7010528436916257636364) (lf 57729796874309) (lf 57729796874309)) (node (lf 909361) (lf 8560172059089269456956) (lf 909361) (lf 909361)) (lf 954870336271843392))) (node (node (node (lf 13221666949) (lf 100059182383132) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884139) (lf 9150512907644345892928) (lf 130304812884139) (lf 130304812884139)) (node (lf 103367511432038938879508502) (lf 855765297222058004) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 140204578824383)) (node (node (lf 10805698697) (lf 9150404802561591132190) (lf 10805698697) (lf 10805698697)) (node (lf 66524816023607) (lf 116009885630506) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810645) (lf 855774093315080228) (lf 1810645) (lf 1810645)) (lf 3440955)) (node (node (lf 10478164998020038606868) (lf 7822257251347178405932) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140200686117047) (lf 882780298319101960) (lf 140200686117047) (lf 140200686117047)) (node (lf 8121032745) (lf 97860293378096) (lf 8121032745) (lf 8121032745)) (lf 136352529055772)) (node (node (lf 31338833174565) (lf 12482871354) (lf 31338833174565) (lf 31338833174565)) (node (lf 7969930299079227113608) (lf 7010564465713276665868) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443662515) (lf 86871619387416))) (node (node (node (lf 9740205152082650513412) (lf 15033171996) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026184060967) (lf 9371954912317672259668) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777753) (lf 91270202916902) (lf 1777753) (lf 1777753)) (lf 794689)) (node (node (lf 12013723795) (lf 8265096195010743402526) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 14965735472) (lf 105016045559979) (lf 105016045559979)) (node (lf 1013431976446263456) (lf 8707628905994274553894) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457357)) (node (node (lf 8191210140077751713934) (lf 9150593961442522431532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575929) (lf 639588116121894924) (lf 4362575929) (lf 4362575929)) (node (lf 16040960235) (lf 1044938474622779440) (lf 16040960235) (lf 16040960235)) (lf 105564055535662)) (node (node (lf 57728186064937) (lf 139651399532616) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695823) (lf 8707908114877520871436) (lf 1695823) (lf 1695823)) (lf 8121147447) (lf 10200924184)))) (node (node (node (node (lf 1335429) (lf 7600923333064909127704) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 9150422830154240180278) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510223439) (lf 8781496933888400261134) (lf 6510223439) (lf 6510223439)) (lf 1121531563521933528)) (node (node (lf 9597722763) (lf 1117015860944044060) (lf 9597722763) (lf 9597722763)) (node (lf 11215908654132681343016) (lf 950352989393338382) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9150593986187708924056) (lf 1044938478381236284) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3359007)) (node (node (lf 10671546515) (lf 7379562412976084877352) (lf 10671546515) (lf 10671546515)) (node (lf 12685107373) (lf 1071979319612260414) (lf 12685107373) (lf 12685107373)) (node (lf 7315693605) (lf 855777391849898026) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 1351717) (lf 954868679756480558) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 6936714439023520940044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773452495) (lf 1099009158747635760) (lf 140203773452495) (lf 140203773452495)) (lf 17047249022))) (node (node (node (lf 4630618117) (lf 864777994168942620) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 9150539925943575281722) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135043605) (lf 765693304271880212) (lf 64327135043605) (lf 64327135043605)) (lf 16443613373)) (node (node (lf 43433863667727) (lf 100066161770526) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 122606552743972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1663131) (lf 8560054952304818077732) (lf 1663131) (lf 1663131)) (lf 3195179)) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 6936723444023752441864) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927719) (lf 8560136020396645777450) (lf 7449927719) (lf 7449927719)) (lf 3506559)) (node (node (lf 88859811084653856798556166) (lf 1117015860944044078) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485877828) (lf 8781415867995595816972) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726385) (lf 8781587031169715273788) (lf 7315726385) (lf 7315726385)) (lf 1144024269602144328))) (node (node (node (lf 2617319431) (lf 5100650524) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 9371954901322555981888) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023641) (lf 8560136008302017871892) (lf 2023641) (lf 2023641)) (lf 1148555359906676926)) (node (node (lf 14026907785) (lf 9150422816960100646942) (lf 14026907785) (lf 14026907785)) (node (lf 66524816023593) (lf 950362886877184042) (lf 66524816023593) (lf 66524816023593)) (node (lf 778271) (lf 1071946878650089508) (lf 778271) (lf 778271)) (lf 3309885)) (node (node (lf 10551960982613777399830) (lf 8265042159511796252716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866527) (lf 1071931485487235080) (lf 140200551866527) (lf 140200551866527)) (node (lf 136904835915977) (lf 1098976173398310960) (lf 136904835915977) (lf 136904835915977)) (lf 954870333990141982)) (node (node (lf 26940786663433) (lf 136351925076026) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443753096) (lf 7010609501709550452748) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2007157) (lf 9150296712871999160344))) (node (node (node (lf 10268778631) (lf 1116992771199516700) (lf 10268778631) (lf 10268778631)) (node (lf 34637770743847) (lf 950352988990685192) (lf 34637770743847) (lf 34637770743847)) (node (lf 5973385241) (lf 93469226172458) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 117108257235091) (lf 9372062969021915398174) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 122608297689136) (lf 105015911276699) (lf 105015911276699)) (node (lf 1925349) (lf 936839987327270950) (lf 1925349) (lf 1925349)) (lf 3457359)) (node (node (lf 12953329823) (lf 12885426222) (lf 12953329823) (lf 12953329823)) (node (lf 12953567420) (lf 666609713886167052) (lf 12953567420) (lf 12953567420)) (node (lf 16846282987) (lf 882809985133166640) (lf 16846282987) (lf 16846282987)) (lf 123156241842222)) (node (node (lf 128104447402149) (lf 16643981388) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929432590) (lf 87970460073998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712130791) (lf 1143997876691910680)))) (node (node (node (node (lf 1597575) (lf 8265042148516679974936) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 1008906378532192310) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223433) (lf 738678309751390228) (lf 6510223433) (lf 6510223433)) (lf 2089211)) (node (node (lf 10403045515) (lf 9150341752166807830558) (lf 10403045515) (lf 10403045515)) (node (lf 133602945163411) (lf 950352989795991572) (lf 133602945163411) (lf 133602945163411)) (node (lf 1007691) (lf 1071984265401319528) (lf 1007691) (lf 1007691)) (lf 3490079)) (node (node (lf 12282159239) (lf 8265006128515753967656) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244535) (lf 7010393326728413020168) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906709733) (lf 1062942977795948586) (lf 15906709733) (lf 15906709733)) (lf 3457393)) (node (node (lf 10773348921001831055364) (lf 1008916274136809518) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 8781388846397831544844) (lf 13893181639) (lf 13893181639)) (node (lf 139654017663182) (lf 8560226096787239862322) (lf 139654017663182) (lf 139654017663182)) (lf 1144021519950659638))) (node (node (node (lf 9463472261) (lf 11274616860) (lf 9463472261) (lf 9463472261)) (node (lf 33538124849165) (lf 9372062984415078187066) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470204565) (lf 846758097833033748) (lf 134704470204565) (lf 134704470204565)) (lf 137455329968316)) (node (node (lf 10671480967) (lf 10603823134) (lf 10671480967) (lf 10671480967)) (node (lf 100617327796375) (lf 950363985986175012) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 90163711967268) (lf 6510321749) (lf 6510321749)) (lf 3211569)) (node (node (lf 10671579283) (lf 123156845821996) (lf 10671579283) (lf 10671579283)) (node (lf 34638307647519) (lf 765686707202113544) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638257831) (lf 7674701312056231444522) (lf 15638257831) (lf 15638257831)) (lf 878304192119652376)) (node (node (lf 127004935774343) (lf 105565330604086) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035269) (lf 846753699786522636) (lf 128107132035269) (lf 128107132035269)) (node (lf 860241) (lf 9003074060844199149628) (lf 860241) (lf 860241)) (lf 1008922877850550356))) (node (node (node (lf 11208302727) (lf 139646432821276) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674252) (lf 9150539933640156676168) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728663) (lf 8707718968091217477652) (lf 1728663) (lf 1728663)) (lf 8523817057)) (node (node (lf 114358739894408) (lf 7822284265248361283614) (lf 114358739894408) (lf 114358739894408)) (node (lf 11511308765289750265880) (lf 950367284923760682) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826975) (lf 8707709969688055742500) (lf 1826975) (lf 1826975)) (lf 3547567)) (node (node (lf 105014166282395) (lf 1008900880974053420) (lf 105014166282395) (lf 105014166282395)) (node (lf 9371810785588751548574) (lf 7231970428395444469768) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 128108474212521) (lf 114354578456624) (lf 128108474212521) (lf 128108474212521)) (lf 878307491728326696)) (node (node (lf 57727112241161) (lf 113262583201856) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 8707709956493916209164) (lf 13893197963) (lf 13893197963)) (lf 16443662549) (lf 7084306412609045069848))) (node (node (node (lf 110512261111943) (lf 105558217064476) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026049810447) (lf 950349690724188172) (lf 61026049810447) (lf 61026049810447)) (node (lf 5973286937) (lf 1062942981286101034) (lf 5973286937) (lf 5973286937)) (lf 3293449)) (node (node (lf 116558434312338) (lf 1008898681950552104) (lf 116558434312338) (lf 116558434312338)) (node (lf 9224227824150620029098) (lf 130856044576816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 846767993437749286) (lf 1990887) (lf 1990887)) (lf 3424597)) (node (node (lf 15100813465) (lf 14227767342) (lf 15100813465) (lf 15100813465)) (node (lf 565315) (lf 8707529812508821061644) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 1098982770468175920) (lf 15772246187) (lf 15772246187)) (lf 12483584058)) (node (node (lf 127554691580068) (lf 136353267253326) (lf 127554691580068) (lf 127554691580068)) (node (lf 131405532717199) (lf 8707601871202370748430) (lf 131405532717199) (lf 131405532717199)) (lf 17114783975) (lf 109961363914776))))) (node (node (node (node (node (lf 90119) (lf 136349643374616) (lf 90119) (lf 90119)) (node (lf 32438747504683) (lf 136354475212896) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 78069084061710) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528306077753)) (node (node (lf 13490135177) (lf 1144019866924613660) (lf 13490135177) (lf 13490135177)) (node (lf 91277957943850287122169870) (lf 122604942131212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564368537) (lf 129753110380592) (lf 14564368537) (lf 14564368537)) (lf 3408153)) (node (node (lf 2080579607) (lf 11274911784) (lf 2080579607) (lf 2080579607)) (node (lf 1548349) (lf 104459175182392) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 8560136018197622521894) (lf 1925283) (lf 1925283)) (lf 3391835)) (node (node (lf 319523) (lf 1116992771199516718) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 846764700271607820) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307833233580) (lf 1044949469739221040) (lf 130307833233580) (lf 130307833233580)) (lf 13826023502))) (node (node (node (lf 1597587) (lf 8265096191712208519192) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 9150593966940080570422) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329751240) (lf 1062937482922655764) (lf 123159329751240) (lf 123159329751240)) (lf 17114816747)) (node (node (lf 1155085) (lf 8264916051025648255006) (lf 1155085) (lf 1155085)) (node (lf 1089973376418857106) (lf 14966587440) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2056413) (lf 8560036937906308562980) (lf 2056413) (lf 2056413)) (lf 3260709)) (node (node (lf 10330573028832560988180) (lf 9371954888128416448552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356211743) (lf 7010429355525432049672) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676933) (lf 846770192461004842) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 139646433067054) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 765688905688498188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909417) (lf 1062977062656868408) (lf 909417) (lf 909417)) (lf 1144021520219095098))) (node (node (node (lf 11074117765) (lf 11543085084) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1008911876090331200) (lf 95119232770189) (lf 95119232770189)) (node (lf 729159) (lf 1071938082557001748) (lf 729159) (lf 729159)) (lf 2089087)) (node (node (lf 9597722761) (lf 7084369466302363254814) (lf 9597722761) (lf 9597722761)) (node (lf 1107986125593821334) (lf 122606686961702) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241755165) (lf 1062939679261065252) (lf 6241755165) (lf 6241755165)) (lf 3277113)) (node (node (lf 33537050976269) (lf 8264961094718503436332) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115691405471) (lf 74770549178376) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076870068535266164902) (lf 8560226092389193351210) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1597468)) (node (node (lf 1035927981061849222) (lf 139650191573046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 1062926485121531916) (lf 128107132035209) (lf 128107132035209)) (lf 1990771) (lf 10200776728))) (node (node (node (lf 1122313) (lf 622620) (lf 1122313) (lf 1122313)) (node (lf 61026184060971) (lf 9371900865823608832078) (lf 61026184060971) (lf 61026184060971)) (node (lf 1630359) (lf 882795697656070180) (lf 1630359) (lf 1630359)) (lf 991329)) (node (node (lf 3422724115) (lf 1116979577060163614) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 1098994318964588586) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8302034753247350751392) (lf 8707908128071660404772) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3424585)) (node (node (lf 8191210140627843104918) (lf 8265096202707324796972) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592317) (lf 9002857859474782650376) (lf 4362592317) (lf 4362592317)) (node (lf 9150634525732254580904) (lf 855787287454646320) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 954870334929666092)) (node (node (lf 57728185999397) (lf 13422395464) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 9002866868873060663308) (lf 59928551661581) (lf 59928551661581)) (lf 1117027414004498644) (lf 8264916047727113371672)))) (node (node (node (node (lf 1106053) (lf 9150422813661565763608) (lf 1106053) (lf 1106053)) (node (lf 102815948431499) (lf 837769591349788726) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436465229) (lf 7231970431693979353102) (lf 5436465229) (lf 5436465229)) (lf 1121531563521933528)) (node (node (lf 2885787659) (lf 116553870311452) (lf 2885787659) (lf 2885787659)) (node (lf 4362477615) (lf 1004406080392364044) (lf 4362477615) (lf 4362477615)) (node (lf 16711885001) (lf 127554087092280) (lf 16711885001) (lf 16711885001)) (lf 3440925)) (node (node (lf 10671562903) (lf 139649252048936) (lf 10671562903) (lf 10671562903)) (node (lf 1423172670715281452) (lf 1044951124644003900) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 8929278100447367282850) (lf 8781713119864653971494) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408225)) (node (node (lf 1368227) (lf 1116994970222805038) (lf 1368227) (lf 1368227)) (node (lf 1026937276696404162) (lf 738667307924226060) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449731119) (lf 1099005860212703280) (lf 7449731119) (lf 7449731119)) (lf 16644333688))) (node (node (node (lf 2483101701) (lf 9372062965723380514840) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 1008908577555447866) (lf 59926403964941) (lf 59926403964941)) (node (lf 1990867) (lf 6936723450620822208532) (lf 1990867) (lf 1990867)) (lf 16846332093)) (node (node (lf 11610988677) (lf 86866519244830) (lf 11610988677) (lf 11610988677)) (node (lf 31339772796967) (lf 950352990869733412) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056403) (lf 6936741473815424745508) (lf 2056403) (lf 2056403)) (lf 3211559)) (node (node (lf 972861642219094152) (lf 1008900880973807660) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823350956063) (lf 8707601867903835865096) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369543845) (lf 7010609518202224869418) (lf 15369543845) (lf 15369543845)) (lf 3416479)) (node (node (lf 30239724216359) (lf 1144027563506122798) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 7231889365801174908940) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449747505) (lf 8707746011679214305340) (lf 7449747505) (lf 7449747505)) (lf 1008913531800387648))) (node (node (node (lf 13221798021) (lf 102258474074140) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 8265096213702441074752) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777875) (lf 882786895388934164) (lf 1777875) (lf 1777875)) (lf 140204310388927)) (node (node (lf 14026924169) (lf 7084387480700872769566) (lf 14026924169) (lf 14026924169)) (node (lf 31339772715033) (lf 122606955397162) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 936838887815708708) (lf 794719) (lf 794719)) (lf 3473723)) (node (node (lf 10478164998020038606860) (lf 8264979109117012951084) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140200686117023) (lf 936823494652854280) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047028777) (lf 846774590507466800) (lf 7047028777) (lf 7047028777)) (lf 139651063988252)) (node (node (lf 22542605918217) (lf 113262180548666) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 846753699786588172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880243) (lf 7084261376612771282968))) (node (node (node (lf 79791760605869319544422404) (lf 16643981340) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34637904994319) (lf 9372062998708729348180) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510288981) (lf 846768000148668454) (lf 6510288981) (lf 6510288981)) (lf 1729451534196670528)) (node (node (lf 7748434236364146507923) (lf 9150539910550412492830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 116011093688368) (lf 105016045559963) (lf 105016045559963)) (node (lf 843877) (lf 91263223595046) (lf 843877) (lf 843877)) (lf 3490125)) (node (node (lf 10805829785) (lf 9371954890327439704108) (lf 10805829785) (lf 10805829785)) (node (lf 4362543153) (lf 8781289767206029213708) (lf 4362543153) (lf 4362543153)) (node (lf 16846266603) (lf 1062952873400696880) (lf 16846266603) (lf 16846266603)) (lf 107215269134382)) (node (node (lf 57727649128457) (lf 13825065036) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523139655) (lf 8781713105571002810380) (lf 44535523139655) (lf 44535523139655)) (lf 8523800631) (lf 954846689523777560)))) (node (node (node (node (lf 1597573) (lf 7822284261949826400280) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 864791189114060854) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 8781505941087655018510) (lf 53331750395977) (lf 53331750395977)) (lf 136905708339416)) (node (node (lf 10403029131) (lf 1144037459110920220) (lf 10403029131) (lf 10403029131)) (node (lf 11289668611578869858322) (lf 122605076348942) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 761931) (lf 1062952876890751036) (lf 761931) (lf 761931)) (lf 3408159)) (node (node (lf 12282159251) (lf 864783492532666408) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 6272523563778688778248) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 882798990016774186) (lf 7852564549) (lf 7852564549)) (lf 3342697)) (node (node (lf 10773096719422698307588) (lf 1008911876090232878) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1026937276495052932) (lf 7010501415318493364236) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1144045712696983758) (lf 1062947375842525234) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 878304194132918326))) (node (node (node (lf 2483200005) (lf 900806791724777500) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350157) (lf 9371900854828492554298) (lf 33538393350157) (lf 33538393350157)) (node (lf 102762974726248130400632900) (lf 6936741465019331723284) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443482301)) (node (node (lf 9961593105863866925062) (lf 102265185058846) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015642841255) (lf 122606552809508) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056347) (lf 8707628904894762926116) (lf 2056347) (lf 2056347)) (lf 3375405)) (node (node (lf 2080612379) (lf 109962706092076) (lf 2080612379) (lf 2080612379)) (node (lf 34638576082975) (lf 7010510420318724866056) (lf 34638576082975) (lf 34638576082975)) (node (lf 6912794663) (lf 8707709972986590625834) (lf 6912794663) (lf 6912794663)) (lf 3277185)) (node (node (lf 88859811120682653817520134) (lf 1144037459110920238) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 9002776796880513089548) (lf 128106595147973) (lf 128106595147973)) (node (lf 893009) (lf 8707908141265799938108) (lf 893009) (lf 893009)) (lf 136352529055820))) (node (node (node (lf 2617368583) (lf 116553870065692) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 9372062987713613070400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1777815) (lf 8707709960891962720276) (lf 1777815) (lf 1777815)) (lf 1148553160883421374)) (node (node (lf 14027071629) (lf 7379562407478526738462) (lf 14027071629) (lf 14027071629)) (node (lf 66524816023577) (lf 1004406082405629994) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 7231970443788607258660) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 10551960982613777399822) (lf 9150485875051465343020) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551833759) (lf 7010564463514253410312) (lf 140200551833759) (lf 140200551833759)) (node (lf 136904835915945) (lf 103358120001584) (lf 136904835915945) (lf 136904835915945)) (lf 1008913529518686238)) (node (node (lf 57727649128487) (lf 139650460008506) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 7231970430594467725324) (lf 1663051) (lf 1663051)) (lf 1675405039932162148) (lf 9371657641756916432920))) (node (node (node (lf 11342520455) (lf 864793387331960860) (lf 11342520455) (lf 11342520455)) (node (lf 25841409253391) (lf 116007603929096) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967257) (lf 93469226237994) (lf 8120967257) (lf 8120967257)) (lf 3178761)) (node (node (lf 117108257235077) (lf 94569274638376) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 116011630624816) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990885) (lf 1044926379994775590) (lf 1990885) (lf 1990885)) (lf 3539279)) (node (node (lf 15100813471) (lf 13422362670) (lf 15100813471) (lf 15100813471)) (node (lf 106115624304800) (lf 6936642381429482881036) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040943819) (lf 1044939574134423600) (lf 16040943819) (lf 16040943819)) (lf 136350381572142)) (node (node (lf 128104447402121) (lf 17046683724) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967755) (lf 1071944681774759950) (lf 131405666967755) (lf 131405666967755)) (lf 16712130743) (lf 100065759117336)))) (node (node (node (node (lf 1204363) (lf 1008889885857775640) (lf 1204363) (lf 1204363)) (node (lf 33538393350187) (lf 7822347328837284118582) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085573321) (lf 765699907515662356) (lf 123709085573321) (lf 123709085573321)) (lf 2056435)) (node (node (lf 11476787339) (lf 94568603549726) (lf 11476787339) (lf 11476787339)) (node (lf 133603213598867) (lf 116008409235476) (lf 133603213598867) (lf 133603213598867)) (node (lf 614427) (lf 747687701318516772) (lf 614427) (lf 614427)) (lf 3522847)) (node (node (lf 6715326495144419672198) (lf 9150449844055423057960) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244527) (lf 8707493781512778776584) (lf 35738356244527) (lf 35738356244527)) (node (lf 16443580645) (lf 1071950177184907306) (lf 16443580645) (lf 16443580645)) (lf 3482023)) (node (node (lf 95119098552453) (lf 1117002666804314158) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 747674507178983436) (lf 15503794375) (lf 15503794375)) (node (lf 139654017630414) (lf 1044938474622779448) (lf 139654017630414) (lf 139654017630414)) (lf 878307492936286266))) (node (node (node (lf 10000343173) (lf 864783491727163420) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723173) (lf 900825483691229248) (lf 59927477723173) (lf 59927477723173)) (node (lf 9003002018649834406084) (lf 855765297221992468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 137455329837244)) (node (node (lf 13892706439) (lf 116558836432926) (lf 13892706439) (lf 13892706439)) (node (lf 105015642742935) (lf 1004407181514620964) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 846766893926055972) (lf 6510321741) (lf 6510321741)) (lf 3244337)) (node (node (lf 10671579275) (lf 136350985551916) (lf 10671579275) (lf 10671579275)) (node (lf 69823216672815) (lf 6936741458422261956616) (lf 69823216672815) (lf 69823216672815)) (node (lf 16577847527) (lf 8707718980185845383210) (lf 16577847527) (lf 16577847527)) (lf 878307490654584856)) (node (node (lf 819747502366670982) (lf 12214435894) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455598217) (lf 855760899175481356) (lf 114912455598217) (lf 114912455598217)) (node (lf 860209) (lf 8781695118660283990078) (lf 860209) (lf 860209)) (lf 1144030866671910996))) (node (node (node (lf 11208351879) (lf 12214255644) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 9371900862525073948744) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1827015) (lf 8560172037099036901396) (lf 1827015) (lf 1827015)) (lf 8523817025)) (node (node (lf 114359947870348) (lf 9150449838557864919070) (lf 114359947870348) (lf 114359947870348)) (node (lf 11511308769138242289688) (lf 950373881993625642) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1843297) (lf 7674701308757696561188) (lf 1843297) (lf 1843297)) (lf 3260741)) (node (node (lf 105014166282391) (lf 1116987273641558060) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019871287689374) (lf 7674692286165279014920) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 136904835670185) (lf 127550328602672) (lf 136904835670185) (lf 136904835670185)) (lf 1144006675268616232)) (node (node (lf 31339370061861) (lf 116561118134336) (lf 31339370061861) (lf 31339370061861)) (node (lf 1053955576127045770) (lf 8781496932788888633356) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712114405) (lf 756688305382555672))) (node (node (node (lf 10268778629) (lf 927847081589604380) (lf 10268778629) (lf 10268778629)) (node (lf 61027123585063) (lf 1004392886252634124) (lf 61027123585063) (lf 61027123585063)) (node (lf 8120901657) (lf 1098971778305130538) (lf 8120901657) (lf 8120901657)) (lf 3195149)) (node (node (lf 954846693886673028) (lf 1116985074618056744) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 130856849883184) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 936839987327336486) (lf 1892547) (lf 1892547)) (lf 3473749)) (node (node (lf 123708011454617) (lf 15033172014) (lf 123708011454617) (lf 123708011454617)) (node (lf 1614019) (lf 738678309214519308) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 936856480001851440) (lf 1941613) (lf 1941613)) (lf 13087752250)) (node (node (lf 1044928033423917192) (lf 139651802185806) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532684431) (lf 6936723447322287325198) (lf 131405532684431) (lf 131405532684431)) (lf 17114783927) (lf 10201169944))))) (node (node (node (node (node (lf 155655) (lf 139648178307096) (lf 155655) (lf 155655)) (node (lf 32438747488267) (lf 139653010145376) (lf 32438747488267) (lf 32438747488267)) (node (lf 1712209) (lf 846754799298150414) (lf 1712209) (lf 1712209)) (lf 8121032761)) (node (node (lf 13490266249) (lf 1117002666804314140) (lf 13490266249) (lf 13490266249)) (node (lf 26941189365801) (lf 116007872430092) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101272265) (lf 130852622024752) (lf 15101272265) (lf 15101272265)) (lf 3424537)) (node (node (lf 3691192343) (lf 116559507521576) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026797) (lf 116011227922488) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990851) (lf 8707709970787567370278) (lf 1990851) (lf 1990851)) (lf 3473755)) (node (node (lf 352291) (lf 102259682132014) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1062937482385784844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1957999) (lf 1062963868517138480) (lf 1957999) (lf 1957999)) (lf 14228676692))) (node (node (node (lf 7158066364012550996100) (lf 9150539907251877609496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 864793388137316410) (lf 59926403964965) (lf 59926403964965)) (node (lf 696403) (lf 1071944682177413140) (lf 696403) (lf 696403)) (lf 17114816699)) (node (node (lf 42334217805837) (lf 9371720695450234617886) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929061901273685835922) (lf 129757338665068) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810587) (lf 8707610890496253411364) (lf 1810587) (lf 1810587)) (lf 3309861)) (node (node (lf 88520954912905) (lf 9372062974519473537064) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956087) (lf 1062937482117349384) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906676901) (lf 855777391849963562) (lf 15906676901) (lf 15906676901)) (lf 3449251)) (node (node (lf 1026913085091496068) (lf 954876376337989678) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646665) (lf 765688906225369100) (lf 1646665) (lf 1646665)) (node (lf 7449944113) (lf 1071986461069115448) (lf 7449944113) (lf 7449944113)) (lf 900827140743299136))) (node (node (node (lf 13221601413) (lf 954857684640038940) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 1116998268757835840) (lf 130303739125925) (lf 130303739125925)) (node (lf 729111) (lf 7010564470111323176980) (lf 729111) (lf 729111)) (lf 8523735103)) (node (node (lf 10805698701) (lf 819741998700740638) (lf 10805698701) (lf 10805698701)) (node (lf 1107989974220062870) (lf 122606687027238) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305045) (lf 1071946878650023972) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 10478020865789331144716) (lf 9371765739143089799212) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140200686117051) (lf 846751500763267080) (lf 140200686117051) (lf 140200686117051)) (node (lf 1908841) (lf 8707800044979138199594) (lf 1908841) (lf 1908841)) (lf 107214866432028)) (node (node (lf 1384489) (lf 105565599039546) (lf 1384489) (lf 1384489)) (node (lf 128107668906121) (lf 1071933684510490636) (lf 128107668906121) (lf 128107668906121)) (lf 8255348851) (lf 83567984214040))) (node (node (node (lf 40134926082057) (lf 13825064988) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637904994343) (lf 9372062995410194464846) (lf 34637904994343) (lf 34637904994343)) (node (lf 2023575) (lf 1062939682751217700) (lf 2023575) (lf 2023575)) (lf 991297)) (node (node (lf 10403094675) (lf 1144001175227039774) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 116010422517808) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976714764448) (lf 765703199339659302) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375437)) (node (node (lf 8191210140627843104910) (lf 9150539918246993887276) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592313) (lf 8707718961494147710984) (lf 4362592313) (lf 4362592313)) (node (lf 1117020816129196200) (lf 882808885621522480) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 1335342)) (node (node (lf 57727112224777) (lf 116561655005256) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 8707745985290935238668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023543) (lf 9150359763266782461976)))) (node (node (node (node (lf 1138821) (lf 7379562404179991855128) (lf 1138821) (lf 1138821)) (node (lf 837764100167843978) (lf 7822257256844736544822) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750412361) (lf 8560136005003482988558) (lf 53331750412361) (lf 53331750412361)) (lf 136905708437736)) (node (node (lf 5033271307) (lf 123151745384476) (lf 5033271307) (lf 5033271307)) (node (lf 3288703017) (lf 950363984375562252) (lf 3288703017) (lf 3288703017)) (node (lf 14564270233) (lf 129753110380600) (lf 14564270233) (lf 14564270233)) (lf 3473693)) (node (node (lf 10268893319) (lf 7084369471799921393704) (lf 10268893319) (lf 10268893319)) (node (lf 1423172670715166748) (lf 1062965523153518652) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 7047258149) (lf 93462246850602) (lf 7047258149) (lf 7047258149)) (lf 3440993)) (node (node (lf 1400995) (lf 900825483422728238) (lf 1400995) (lf 1400995)) (node (lf 954873085387358340) (lf 6567779557548658819084) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69826438094895) (lf 1071986461069115440) (lf 69826438094895) (lf 69826438094895)) (lf 16644595832))) (node (node (node (lf 4630585349) (lf 86864505847836) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350181) (lf 7822347331036307374138) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728659) (lf 7010510426915794632724) (lf 1728659) (lf 1728659)) (lf 16846266557)) (node (node (lf 94567463469188) (lf 927828389891784734) (lf 94567463469188) (lf 94567463469188)) (node (lf 34638441930791) (lf 1004396186398179364) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728667) (lf 7010528450110397169700) (lf 1728667) (lf 1728667)) (lf 3227943)) (node (node (lf 972865490711134344) (lf 100067101294636) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638576148527) (lf 747672308155727880) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 7231970447087142141994) (lf 1892455) (lf 1892455)) (lf 3383707)) (node (node (lf 88858040197222780681601030) (lf 1117009263874179118) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 8560054939110678544396) (lf 57729259970569) (lf 57729259970569)) (node (lf 893033) (lf 8560226102284798001212) (lf 893033) (lf 893033)) (lf 1116999922857476160))) (node (node (node (lf 1105927) (lf 105557411610652) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 9150539929242110165056) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827033) (lf 1044916484390191124) (lf 1827033) (lf 1827033)) (lf 1148555360443678942)) (node (node (lf 14027071631) (lf 837756397210255390) (lf 14027071631) (lf 14027071631)) (node (lf 66524279136281) (lf 950357389318963242) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1044925280483213348) (lf 778319) (lf 778319)) (lf 3506491)) (node (node (lf 10478164998020038557708) (lf 9371783753541599313964) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105015911309471) (lf 1044909887320358920) (lf 105015911309471) (lf 105015911309471)) (node (lf 66527500509225) (lf 855781789896425520) (lf 66527500509225) (lf 66527500509225)) (lf 13087522846)) (node (node (lf 57727112241189) (lf 116560715481146) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 855760899175546892) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846315699) (lf 711652309108768792))) (node (node (node (lf 9740205152083657170950) (lf 17046683676) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61027123601455) (lf 9372063005305799114848) (lf 61027123601455) (lf 61027123601455)) (node (lf 5973385289) (lf 855775199403425830) (lf 5973385289) (lf 5973385289)) (lf 3252619)) (node (node (lf 1220629) (lf 9371900839435329765406) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 122608163455024) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 846767993437683750) (lf 942183) (lf 942183)) (lf 3359055)) (node (node (lf 106113677910169) (lf 12214255662) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806208975238779568176) (lf 720657313635139596) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906726091) (lf 1071960072789655600) (lf 15906726091) (lf 15906726091)) (lf 109962102112302)) (node (node (lf 57728185999369) (lf 14227767372) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465414) (lf 9003074034455920082956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16712130803) (lf 1008889885857529880)))) (node (node (node (node (lf 1138823) (lf 9150449835259330035736) (lf 1138823) (lf 1138823)) (node (lf 1053944578863022218) (lf 9150449851752004452406) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436448841) (lf 8781695092272004923406) (lf 5436448841) (lf 5436448841)) (lf 136905574121688)) (node (node (lf 11476770955) (lf 1144050653250650140) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 1004407180038225934) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1007709) (lf 1071960076145508412) (lf 1007709) (lf 1007709)) (lf 3440927)) (node (node (lf 10671546503) (lf 7600923341861002149928) (lf 10671546503) (lf 10671546503)) (node (lf 105565801365676) (lf 630578717843881992) (lf 105565801365676) (lf 105565801365676)) (node (lf 7852564517) (lf 936842186350526506) (lf 7852564517) (lf 7852564517)) (lf 3285391)) (node (node (lf 10773348923201055662114) (lf 1116998268757737518) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1630279) (lf 8560027917512914272268) (lf 1630279) (lf 1630279)) (node (lf 139654017663206) (lf 8560136024794692288562) (lf 139654017663206) (lf 139654017663206)) (lf 878307492667850806))) (node (node (node (lf 4630683653) (lf 86866519113756) (lf 4630683653) (lf 4630683653)) (node (lf 59927477755949) (lf 9150593969139103825978) (lf 59927477755949) (lf 59927477755949)) (node (lf 102762089264516544363790356) (lf 801722100888240148) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 15906611389)) (node (node (lf 10671480971) (lf 105563719991326) (lf 10671480971) (lf 10671480971)) (node (lf 105015642841239) (lf 950362886474530852) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956932425629850) (lf 8781415881189735350308) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506477)) (node (node (lf 3959660571) (lf 11543347244) (lf 3959660571) (lf 3959660571)) (node (lf 69823216705583) (lf 8560036922513145774088) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040927463) (lf 8781496949281563050026) (lf 16040927463) (lf 16040927463)) (lf 107212584484888)) (node (node (lf 100616656707719) (lf 1144050653250650158) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035271) (lf 801717702841729036) (lf 128107132035271) (lf 128107132035271)) (node (lf 892977) (lf 8781695117560772362300) (lf 892977) (lf 892977)) (lf 139651063988300))) (node (node (node (lf 4765048839) (lf 123151745138716) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674276) (lf 7822347338732888768584) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728711) (lf 8781496937186935144468) (lf 1728711) (lf 1728711)) (lf 9408965512754617893054)) (node (node (lf 14027071625) (lf 864777994974527518) (lf 14027071625) (lf 14027071625)) (node (lf 66524279021593) (lf 950363986388828202) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 7674692301558441803812) (lf 1827023) (lf 1827023)) (lf 3375425)) (node (node (lf 10551960982613777367054) (lf 9371846803936382615596) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864796144299327646) (lf 846751500763332616) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 128108608430249) (lf 104457765847088) (lf 128108608430249) (lf 128108608430249)) (lf 1144021518340046878)) (node (node (lf 31338833174537) (lf 109964048269376) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 7674692288364302270476) (lf 5302231115) (lf 5302231115)) (lf 1675405039932047444) (lf 92369177608216))) (node (node (node (lf 13490004103) (lf 1116994970222805020) (lf 13490004103) (lf 13490004103)) (node (lf 61026049810471) (lf 122604673695752) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510288921) (lf 846770199171924010) (lf 6510288921) (lf 6510288921)) (lf 3211529)) (node (node (lf 83572884127876) (lf 11274666024) (lf 83572884127876) (lf 83572884127876)) (node (lf 138001528610987) (lf 127558314950704) (lf 138001528610987) (lf 138001528610987)) (node (lf 1876163) (lf 1062940778772693030) (lf 1876163) (lf 1876163)) (lf 3375445)) (node (node (lf 123708011454623) (lf 622638) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953567392) (lf 7010429357724455305228) (lf 12953567392) (lf 12953567392)) (node (lf 16040943787) (lf 1062953972912341040) (lf 16040943787) (lf 16040943787)) (lf 139648916504622)) (node (node (lf 128104447385737) (lf 116562057658446) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405666967751) (lf 738668407435853838) (lf 131405666967751) (lf 131405666967751)) (lf 17114783987) (lf 102264782405656)))) (node (node (node (node (lf 1335435) (lf 1116976278525280280) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 8265096208204882935862) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448521) (lf 87970862727188) (lf 14027448521) (lf 14027448521)) (lf 2056427)) (node (node (lf 13624270987) (lf 6715389548831227346974) (lf 13624270987) (lf 13624270987)) (node (lf 837769598262853778) (lf 122605479002132) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608356753915930) (lf 747687701855387684) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178789)) (node (node (lf 1253401) (lf 9371810772940340330536) (lf 1253401) (lf 1253401)) (node (lf 35738356244511) (lf 6936615357632695353352) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638241477) (lf 1098971775351783466) (lf 15638241477) (lf 15638241477)) (lf 3228021)) (node (node (lf 125905692598437) (lf 1144024264971190318) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 6936723446222775697420) (lf 13490512007) (lf 13490512007)) (node (lf 1144045712696983758) (lf 1062952873400696888) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 954865386523361338))) (node (node (node (lf 11074084997) (lf 1008898681950502940) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 8265042170506912530496) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117540287063797563540) (lf 882786895388868628) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 137454792966332)) (node (node (lf 13892837519) (lf 123155906297886) (lf 13892837519) (lf 13892837519)) (node (lf 855784546461073558) (lf 1044957720103157796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321693) (lf 855774093315014692) (lf 6510321693) (lf 6510321693)) (lf 3260721)) (node (node (lf 12550660251) (lf 139649520484396) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672799) (lf 7231889363602151653384) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040911015) (lf 8781505956480817807402) (lf 16040911015) (lf 16040911015)) (lf 1144021517937393688)) (node (node (lf 1035927981128999074) (lf 116560447045686) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107668906181) (lf 882782497342357516) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047094321) (lf 9003074061943710777406) (lf 7047094321) (lf 7047094321)) (lf 1144037463741677664))) (node (node (node (lf 11208417415) (lf 12482723868) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 9372062992111659581512) (lf 26941189349415) (lf 26941189349415)) (node (lf 2023647) (lf 765702107344224292) (lf 2023647) (lf 2023647)) (lf 1040481)) (node (node (lf 114359947870344) (lf 9150485867354883948574) (lf 114359947870344) (lf 114359947870344)) (node (lf 1531963) (lf 1044951123436044330) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517712) (lf 8560145024297365651492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293509)) (node (node (lf 105014166282383) (lf 1144008871808434220) (lf 105014166282383) (lf 105014166282383)) (node (lf 1144019871287656606) (lf 8560136001704948105224) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1117020816129425608) (lf 129749620293680) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 11544059948)) (node (node (lf 26940786647049) (lf 123158187999296) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 9002857861673805905932) (lf 42336231399437) (lf 42336231399437)) (lf 16712114389) (lf 9150341748868272947224))) (node (node (node (lf 11342520453) (lf 954868679756480540) (lf 11342520453) (lf 11342520453)) (node (lf 61026049777679) (lf 950352989259120652) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101272277) (lf 10737877040) (lf 15101272277) (lf 15101272277)) (lf 3293453)) (node (node (lf 116558232961156) (lf 1144006672784932904) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150619963546) (lf 134154579509296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 1044926379994841126) (lf 1892515) (lf 1892515)) (lf 3359063)) (node (node (lf 15101075617) (lf 16643981358) (lf 15101075617) (lf 15101075617)) (node (lf 1630403) (lf 765699906978791436) (lf 1630403) (lf 1630403)) (node (lf 7315497005) (lf 1044942872669356080) (lf 7315497005) (lf 7315497005)) (lf 12886237248)) (node (node (lf 127554691580040) (lf 123159530176596) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125297862) (lf 8707610878401625505806) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372063017957968363702) (lf 113259898847256))))) (node (node (node (node (node (lf 155659) (lf 7822239225953552613400) (lf 155659) (lf 155659)) (node (lf 58827831894059) (lf 139654620758136) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523156041) (lf 1062927584633159694) (lf 44535523156041) (lf 44535523156041)) (lf 136905775554793)) (node (node (lf 7379454317793297612932) (lf 1144024264971190300) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719405) (lf 122604942196748) (lf 3288719405) (lf 3288719405)) (node (lf 16711950553) (lf 846774597218435122) (lf 16711950553) (lf 16711950553)) (lf 3375389)) (node (node (lf 3691241495) (lf 123156577386536) (lf 3691241495) (lf 3691241495)) (node (lf 35738222026781) (lf 122608297689144) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 9002857875967457067046) (lf 1990819) (lf 1990819)) (lf 3318163)) (node (node (lf 417827) (lf 954865381221548078) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 6125057699778824273932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523735119) (lf 1062977062656868400) (lf 8523735119) (lf 8523735119)) (lf 15033720928))) (node (node (node (lf 1089541) (lf 9371900836136794882072) (lf 1089541) (lf 1089541)) (node (lf 33538124898317) (lf 9150449853951027707962) (lf 33538124898317) (lf 33538124898317)) (node (lf 1745107) (lf 738671705970737172) (lf 1745107) (lf 1745107)) (lf 16846315707)) (node (node (lf 9887797121270128132100) (lf 10603577374) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 130852622024787) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 765702099828031524) (lf 1827019) (lf 1827019)) (lf 3326245)) (node (node (lf 720660063086346376) (lf 11543101484) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356146207) (lf 738665108900970504) (lf 35738356146207) (lf 35738356146207)) (node (lf 16443547845) (lf 1044928579018096682) (lf 16443547845) (lf 16443547845)) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 1008919572671741998) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 6936741460621285212172) (lf 44535120453701) (lf 44535120453701)) (node (lf 909393) (lf 7674728343549600366652) (lf 909393) (lf 909393)) (lf 107215269232704))) (node (node (node (lf 11074183301) (lf 376860) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059277) (lf 7822347334334842257472) (lf 103915460059277) (lf 103915460059277)) (node (lf 581655) (lf 846758097833099284) (lf 581655) (lf 581655)) (lf 115457101795695841518534718)) (node (node (lf 14026924173) (lf 7822239229252087496734) (lf 14026924173) (lf 14026924173)) (node (lf 35737953558553) (lf 1004407181648838694) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843421) (lf 7010564478907416199204) (lf 1843421) (lf 1843421)) (lf 3391803)) (node (node (lf 10478164980977407000588) (lf 7379535393577343860780) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691372703) (lf 855758700152225800) (lf 106115691372703) (lf 106115691372703)) (node (lf 8121032777) (lf 8781695107665167712298) (lf 8121032777) (lf 8121032777)) (lf 107215269134364)) (node (node (lf 26940786663461) (lf 109963645616186) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769540) (lf 1098955282677366796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7852679219) (lf 954846689523630104))) (node (node (node (lf 9740061028098481635332) (lf 14227767324) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941189316623) (lf 9150593983432754987092) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002143725928598) (lf 1098968479770247204) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8120967233)) (node (node (lf 12013707411) (lf 9371873817837565493278) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559987) (lf 14160429104) (lf 105016045559987) (lf 105016045559987)) (node (lf 1013431976714698912) (lf 6936741474914936373286) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391821)) (node (node (lf 8191210140627843072142) (lf 9371900847131911159852) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222010417) (lf 6124958620587021942796) (lf 35738222010417) (lf 35738222010417)) (node (lf 1117020815994978472) (lf 936852081955274800) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 1597486)) (node (node (lf 31339370061833) (lf 123158724870216) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939109294114947084) (lf 8707800028486463782924) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523817079) (lf 9371720692151699734552)))) (node (node (node (node (lf 1204357) (lf 864774696439644184) (lf 1204357) (lf 1204357)) (node (lf 1053944578930204834) (lf 8264979114614571089974) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436465225) (lf 8707709957593427836942) (lf 5436465225) (lf 5436465225)) (lf 136905708437720)) (node (node (lf 2885804043) (lf 136347495530524) (lf 2885804043) (lf 2885804043)) (node (lf 4362477609) (lf 1004407179904008204) (lf 4362477609) (lf 4362477609)) (node (lf 16711884953) (lf 936852087324147772) (lf 16711884953) (lf 16711884953)) (lf 3490077)) (node (node (lf 12282175639) (lf 9150404808059149271080) (lf 12282175639) (lf 12282175639)) (node (lf 12953559227) (lf 1062972120223285308) (lf 12953559227) (lf 12953559227)) (node (lf 7315693637) (lf 846770192460939306) (lf 7315693637) (lf 7315693637)) (lf 3473761)) (node (node (lf 1466531) (lf 105558217064494) (lf 1466531) (lf 1466531)) (node (lf 1026930679425286276) (lf 738667308461096972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203773485263) (lf 1099008059235991600) (lf 140203773485263) (lf 140203773485263)) (lf 17046986878))) (node (node (node (lf 2483134469) (lf 10603446300) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 8265096210403906191418) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 765693303735009300) (lf 1744981) (lf 1744981)) (lf 16443613405)) (node (node (lf 1171471) (lf 954849988058660894) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 116009482977316) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056395) (lf 7674611236765148987428) (lf 2056395) (lf 2056395)) (lf 3309863)) (node (node (lf 972865490711117960) (lf 102266124582956) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638576148511) (lf 747672308692598792) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047274535) (lf 7674692304856976687146) (lf 7047274535) (lf 7047274535)) (lf 3408255)) (node (node (lf 88859811120685952419553314) (lf 1144030862041055278) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874249) (lf 8707628891700623392780) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726417) (lf 8707800054874742849596) (lf 7315726417) (lf 7315726417)) (lf 1144021520621748288))) (node (node (node (lf 1006706695) (lf 109955994992668) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 9150593972437638709312) (lf 130304812884133) (lf 130304812884133)) (node (lf 1777863) (lf 7674692292762348781588) (lf 1777863) (lf 1777863)) (lf 1148555360443547838)) (node (node (lf 10805682313) (lf 7822257243650597011486) (lf 10805682313) (lf 10805682313)) (node (lf 35737953443865) (lf 116009885696042) (lf 35737953443865) (lf 35737953443865)) (node (lf 1040479) (lf 1062939679261130788) (lf 1040479) (lf 1040479)) (lf 3244349)) (node (node (lf 10551960965571011592206) (lf 7822320301741961707564) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866551) (lf 1062924286098276360) (lf 140200551866551) (lf 140200551866551)) (node (lf 108807751456828358694338600) (lf 882803388063301680) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 107212987531294)) (node (node (lf 31339370061863) (lf 123157785346106) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443769480) (lf 1062926485121597452) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9224480056519836713138) (lf 7822131139562495524888))) (node (node (node (lf 9740205152083657170948) (lf 1008906378532012060) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61026184060943) (lf 1004392885984198664) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120901717) (lf 1071947981517602854) (lf 8120901717) (lf 8120901717)) (lf 3293443)) (node (node (lf 46731190542357) (lf 9150593953745941037086) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 116011227922480) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892581) (lf 855775192826642470) (lf 1892581) (lf 1892581)) (lf 3408207)) (node (node (lf 123705863954585) (lf 12482723886) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421857) (lf 6272559594774731063308) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906726059) (lf 1098981670956531760) (lf 15906726059) (lf 15906726059)) (lf 10939367470)) (node (node (lf 92919941079177) (lf 15033172044) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465358) (lf 747685508603494414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114800375) (lf 1116976278525034520)))) (node (node (node (node (lf 1204359) (lf 7822320290746845429784) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 8265042165009354391606) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 8781713106670514438158) (lf 6510223437) (lf 6510223437)) (lf 8523833403)) (node (node (lf 13624254603) (lf 92369580261406) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 1071979316391034894) (lf 133603213631667) (lf 133603213631667)) (node (lf 761883) (lf 1062977066146562152) (lf 761883) (lf 761883)) (lf 3473695)) (node (node (lf 12282224791) (lf 7822284270745919422504) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 6936606350433440595976) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 1044928579018031146) (lf 6778560549) (lf 6778560549)) (lf 3375473)) (node (node (lf 88255274378863047984037892) (lf 1144019866924613678) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 8707601870102859120652) (lf 5302198343) (lf 5302198343)) (node (lf 131407344877774) (lf 8707718984583891894322) (lf 131407344877774) (lf 131407344877774)) (lf 1144014371850010678))) (node (node (node (lf 4630814725) (lf 954849988058529820) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 9371954898024021098554) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400632852) (lf 81367618945044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 137455329968348)) (node (node (lf 13892706443) (lf 109961766567966) (lf 13892706443) (lf 13892706443)) (node (lf 135802505322675) (lf 1004406082002976804) (lf 135802505322675) (lf 135802505322675)) (node (lf 1810525) (lf 801730896981262372) (lf 1810525) (lf 1810525)) (lf 3457327)) (node (node (lf 3959676955) (lf 116559775957036) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705567) (lf 765686706665242632) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577798375) (lf 9002857878166480322602) (lf 16577798375) (lf 16577798375)) (lf 13087473688)) (node (node (lf 127005875314855) (lf 102266795671606) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 76969572433932) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315529777) (lf 8781713131959281877052) (lf 7315529777) (lf 7315529777)) (lf 1008922875703066708))) (node (node (node (lf 9597689991) (lf 136347495284764) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 8265096218100487585864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2023635) (lf 8560145015501272629268) (lf 2023635) (lf 2023635)) (lf 1040505)) (node (node (lf 87970460827784) (lf 7600923336363444011038) (lf 87970460827784) (lf 87970460827784)) (node (lf 11511056563710617518104) (lf 1004407181917274154) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2089183) (lf 8560136017098110894116) (lf 2089183) (lf 2089183)) (lf 3440961)) (node (node (lf 86441664369572064459407374) (lf 954857684640301100) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1144019871287689398) (lf 1044909887320424456) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 136904835899561) (lf 107756703383600) (lf 136904835899561) (lf 136904835899561)) (lf 92369915854888)) (node (node (lf 57728185999399) (lf 12885524544) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 8560136003903971360780) (lf 15772278987) (lf 15772278987)) (lf 16712114419) (lf 6715371531134182948888))) (node (node (node (lf 110511187370119) (lf 1144016568389681180) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637770743823) (lf 122604673761288) (lf 34637770743823) (lf 34637770743823)) (node (lf 8120901705) (lf 1044928582776586282) (lf 8120901705) (lf 8120901705)) (lf 3227913)) (node (node (lf 954846693886673028) (lf 864783491727212584) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7010609527555859234970) (lf 129756532932656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 1071947978161651750) (lf 1925351) (lf 1925351)) (lf 3391829)) (node (node (lf 12953329817) (lf 13825065006) (lf 12953329817) (lf 12953329817)) (node (lf 12953551008) (lf 7231790286609372577804) (lf 12953551008) (lf 12953551008)) (node (lf 16846250155) (lf 1071961172301299760) (lf 16846250155) (lf 16846250155)) (lf 13087719478)) (node (node (lf 92919873962120) (lf 123159127523406) (lf 92919873962120) (lf 92919873962120)) (node (lf 131405666967695) (lf 6936714440123032567822) (lf 131405666967695) (lf 131405666967695)) (lf 16577880247) (lf 105563317338136)))) (node (node (node (node (lf 1597579) (lf 7822347312344609701912) (lf 1597579) (lf 1597579)) (node (lf 59926672416811) (lf 9150539923744552026166) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206735) (lf 87970862792724) (lf 15101206735) (lf 15101206735)) (lf 2056379)) (node (node (lf 11476885643) (lf 7379472335485979164702) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322978) (lf 122606553661476) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1810643) (lf 6936723459416915230756) (lf 1810643) (lf 1810643)) (lf 3195173)) (node (node (lf 31337759285257) (lf 9150512894450206359592) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956091) (lf 666607514862911496) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638241445) (lf 7010564482205951082538) (lf 15638241445) (lf 15638241445)) (lf 3277173)) (node (node (lf 774711505958748292) (lf 123151745384494) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503843527) (lf 8707610877302113878028) (lf 15503843527) (lf 15503843527)) (node (lf 7449976937) (lf 882809985133166648) (lf 7449976937) (lf 7449976937)) (lf 954870335869190202))) (node (node (node (lf 13221568645) (lf 1116985074618007580) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 9150485886046581620800) (lf 59927477723149) (lf 59927477723149)) (node (lf 9003002018649834406036) (lf 1044916484390125588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1126034063100707004)) (node (node (lf 113810124955787) (lf 136350046027806) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974220161190) (lf 950352991003951142) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820749) (lf 936838887815643172) (lf 6241820749) (lf 6241820749)) (lf 3162419)) (node (node (lf 12550627467) (lf 7379517379178834346028) (lf 12550627467) (lf 12550627467)) (node (lf 69823216607263) (lf 7674611221371986198536) (lf 69823216607263) (lf 69823216607263)) (node (lf 16577781927) (lf 7674728333653995716650) (lf 16577781927) (lf 16577781927)) (lf 107212987154460)) (node (node (lf 1035920284480454790) (lf 123157516910646) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 936825693676109836) (lf 128106595131529) (lf 128106595131529)) (node (lf 663601) (lf 8781695128555888640080) (lf 663601) (lf 663601)) (lf 1144050657881211000))) (node (node (node (lf 13356032135) (lf 12885426204) (lf 13356032135) (lf 13356032135)) (node (lf 34637904994347) (lf 8265096221399022469198) (lf 34637904994347) (lf 34637904994347)) (node (lf 1826967) (lf 90170691289124) (lf 1826967) (lf 1826967)) (lf 1040449)) (node (node (lf 114359947853960) (lf 9371846796239801221150) (lf 114359947853960) (lf 114359947853960)) (node (lf 33539064487979) (lf 1062965521945559082) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709622460577) (lf 8707718976887310499876) (lf 123709622460577) (lf 123709622460577)) (lf 3342661)) (node (node (lf 105014032031895) (lf 7822347323339725979692) (lf 105014032031895) (lf 105014032031895)) (node (lf 1144019321196298398) (lf 8707709954294892953608) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1117020816129425576) (lf 130849266139184) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 13087637548)) (node (node (lf 57727649128485) (lf 136352327729216) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162629) (lf 8560145011103226118156) (lf 59928820162629) (lf 59928820162629)) (lf 136905641205973) (lf 94568200896536))) (node (node (node (lf 13490004101) (lf 1008911876090232860) (lf 13490004101) (lf 13490004101)) (node (lf 61027123585039) (lf 1004396184787566604) (lf 61027123585039) (lf 61027123585039)) (node (lf 14564368585) (lf 103364830920752) (lf 14564368585) (lf 14564368585)) (lf 3293455)) (node (node (lf 116558434312324) (lf 102265856147496) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224218816401005428890) (lf 134155384815664) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1990891) (lf 7231970444888118886438) (lf 1990891) (lf 1990891)) (lf 3424599)) (node (node (lf 1008911880453079192) (lf 17046683694) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663171) (lf 87970325856268) (lf 1663171) (lf 1663171)) (node (lf 15906726061) (lf 1062957271447273520) (lf 15906726061) (lf 15906726061)) (lf 13087801408)) (node (node (lf 127554691563656) (lf 136353669906516) (lf 127554691563656) (lf 127554691563656)) (node (lf 8191291231262545068174) (lf 765690005736996878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2039929) (lf 116558433779736))))))
set_option maxRecDepth 524288 in
private def p20726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x377630e861b0a151b8e39286e2886b10940778e891bba10d2724c3151aa5254e0bc8e58926717cc309469189b20e6420e8e8c887713641a98e488713109421a42cf91e6187c75e8ecf09a6131c4988ed7059e121c27084211d8a197c147838908760c5c75a893c8877040c09984d102a21a4439686d50d020db4181863b126624dc23c8ea287133b5c3ef42d188760e242c142cf91e624c476b82cf1d9e131c1688edd090a159476f89530a96356a76fc66512613b7626988f309ca138406a84210aca19943f2895300ca152c5a642d1851e23ca167c2d1059e1f9276dc4c11db303bc7254e6389a605e47314ed79d9e3b5624484c709a605e42724ed386060522768cea30246258c0768dfd890237f2767c66f127139862608e609d9b123c30749378bba24da765c5ef0c1d3b261c183b08cdf19a4498400980121c1c3374ec78206048a6e4c4d1067a37221a7c4d7069d3afe26883391b913af675e8ebf11353b1616787de9d7f3afc761c4d302e6398a760c65f12791bb639686ec9d7f24c44798ebf05a224ea75fc93102e623cc1478c7c9c2706347094ea7898e134c0b78ea69d7b226c30f89311d7a24e47608eb51d7d3b061a88ebf8cc224f26afc6451abd37f62138dfc9d7b24c475dc93b0cce24e238cc71b0e313ae622984650c1d3ade04a8bb69d6b135c2f7864e9bfb17746fe4eb388e23a8a596ccf303da2cb235bc71b0d6d0afe0778148857b0af423282be9d6317ec73c434d89b20d32757c4d31d4d3ab60418de080e301ec03880249d57135c30c85fb0692193a363c72b0d8d3aa6212838308653a9e24484e49d4b17d42fc850a8de31c6c3784ea381de048a750c4d31cb1374626c83511ba13a7e29c85609d3b17cc3074e97861e3a5a719c4d90686374236cc4271c651a6e36c869a8d831c943604e9b8e1a1a1639286849d3317c42f6850a9d2f187c31d46fd88921a0439686fc8e3b1c8c38e4e9589ae0d2c0b184b30c9d3a4e082832f1d2539ce265813709ba1c243968103066639ca73ace750d213a4e23a84cb026e1cc40a84e91808203d400d80ac8c4310ac31085ce84f309e46b64e8f89ae18941a886549d1b02f41ff443f884e10fa745c4270875390e2b48e429d1304d418381489d0f0524742c6890d05395609981031caa0542398c73102453a0e30c8e81898e18ea73fc5350a32158273ec0ef1cc310947304e7b8bde39e626b86190c9d39de24781289ceb1cb43844e738d220542738c4d9068e045c0b14e5d891e3972736c13b016a0582725c471084a39b21a6c34d022e37421a7c34f1c9539be2698e628def134418e813702a11b8637b872b0dc139b621b81231cd71bdc39586829cd318942f78e6789ae0d143274e658dee1cac3494e63890e3962730c4370df31be4392868b0291397e29a864c9cbb043c0944e5b8bae176c28546998e221a62344c72b0d11396626384e49caf04cc6e68e558292394e348872d0d0d3946240860e832f00dc0cb4df5812a37d2727c5410a7e119a726c5750b29392e3128e498bf6193a723c0410159391628c855e9c8714642c14247831a025412382129c8315bc04a824b042538a629c8e289c7f14f42ca4dc5813e12d2390c18f0e411a866e286a09c7b122c2334dff8a7a15d46ff81c29c7715bc1074e15831e385271cc0e7053b063c14e4e378a6a1652151c18f054538d60ae83549c67131421f4e318916156c3084e2f81360842716cdc701591b7638386dc870f0de421883869c57063c27b84ff0386005c1524721802a006c0e184f9054919c623f84668c2b19c4390460d8c1a114430a4e2980b6070a33dc7290cf5389e1a485949c4b13fc2ca4e238ad2160a6e2c7230d9d1c9e0c48dc48d7f025405646418e4e1afa31cc63909461902710c05f08cd387e29a85609c3b14d42af46db8db61c7e38a871e87270dec1c94e1b80b606fa70cc1bb037a005427b82149c2f14a40d0c189034137de0c48df69be706246f94e1581ce37ea354c7270d511ab60c4804b0a560692336c66d0d5915ae2b5856d0969069e0c485290b92069c00782a08d631ca43584e138ade0842149c0e3052538460c4800d034d383e2948e0b8312382a706c189034d382e02181a69c130dec025852b071d381e1bd804b0a560e42702c37b009614ac1c94e038312147c0d04e018ade160a6ffc015042119f6383867c9bfb132421f4dfb8b920a8a6fcc5790142084a6fbc5290b920a8c00781a69beb15d41084df3853a0a7c00784f3034d37c639686909bdf148c31b4ded8b92178a3ebc2d105920b4c3eb4deb83fa07dc28f855c9bd3026c2b782148acf134c242842109c515962b384ef0ac90ef6269848709c90ece1de83b308cd379e2ba85969bcb15dc1084de38ae6164a1e8c13b00490f2e1e8844f079515ce2b9857109693786246812c9bbf1cac37b4ddd8df21c943454ddb87b2100a6ecc6250ca118fe30f863e965b2cb45a181d71699166e2ba82148b33166c27b85988e631a44396868085f3123c096412f8d321c443984127825e114c09342ed85da027c10942f785f212cc17b4dd7822204e40b44dd58a3615726e6c4d1026637326e9c57f0b02142a6e8c13d02c5373e3c6878b0a1537361918dc89b97200c4ef82c71381372608381509b8f024c04b84b49b8b011c0d34dc381ce0a826e0c181032d) (ReplayFast.packedGroup 6 0x24aa4a5c4dd0cc6105c4ad472390863d3c4988723129624e24a6c34106e1252e75589458cba24f2391c1710e45227e28c86388e471c8c2e885db12721f7c32e84c101de227421b8e6b1c961bd46ef8df10e16137420c85bf127a18642f78e69113e122c3098e5f0ab623cc0de81a103aa078464d472389821c8c3f188a3128603bc44e813312961a4c34a8ddf0d0a0e247688121059625444794723914a197439187e6914b39ec1b7860d0c7214644b54723898203bc44e860d12ba1c8c181836f1cf625144528f5f12991c8e306895d01de130431c851906e20c5c4b58945114a253409981511d261a4c34a8df10596377c342870911e6048426e8723083225524b5c6390c3217bc711864c92bb187c1878e691d2e18e44a288a5094a1464099858312ba15bc20b82fd1eb20c5c7ab4959869639ea4a8c72312a20e0c4ac494b9e4237244a58e6912d53d862ba82109ebf0cbc3894f5d9e060fc27adc37f0969053e058814e9eb312e426e49478cc6259249fc3831b4d227e44f893f1e42251a7abc7091be23b7a2acc65712d515562aa85590a153d566f88f109ea724ec32c893c9ea315a42854f1d8ab6184a391c063023e3c743914f11826e3c4244ec105020605c444e4f4f9e9e1f8423a89629e9f11c423587e28dbf1b7c3534f4d8b22163c2854f4b8a460e3a7a2c64d0c9e161418b8f4507e13d260998dc89e8f04cc0a843a38746119a7a2c6f30d36054a7a1c5270715126624c83e69e8304cc0a44f3f808a149c1c84f3d872e37fa79dc0bb00493ce602d81c29e6f39d426e4f359cbe1582799c081024d3cc630c8f2f8bde1932796c08102590a5e14b85ce9e57113c231812a9e53155c285470f8de21c3a793c10b02593c8e79184369e4b0e24791cddf0e161372790c32f026e3b7a78fc5ed053d3c761c083889e37131c2b34f198d12051a78bc61f0c793a6e74d87329e2b04141668eb29e270d4c0b14f11866e3a22787c045071d3c3623281629cd739ac21b44338ba210ca785c55b0aae0e3a784c3511e0f18943274f058c9e193418b858502aa0fbc781c6f10d2d3c0631e863b096a14842b685829dff1ca41e64efd827a05a277dc01b01e91b86370843287f315cc1fc83da9df30e641ff4ef79bba18ea77ac03f07191c5629086108233046438a4ebd890e138237dc0850916156c75e46e987060e241f286e90df502e625f838301720e22779c47d1d413bc608880249ddf149c1c74eed898e139a775c58b07e13ba629e81c29dcf18643284ee58bf6193a771c4c71dbb12142704e7d8a3a0e3a1f6c59f07d939ae73581209ce7131423e84e09cab15d4109452b809614ac7064e3b862e3ac270cc6190c9937fe1ea83ec8e6712f476e472d8bba1cae240860d1d1610fc2ab87248e531184309472580920e3a391c48b0ab60f3423086108e37161c1f6471582260092372c3e507da1bb437240f1890603c2168c42705a11c4e2688e548e23130473e470788ea39ca0cbc517032d1c160c68e18852b063471d4293831a37fa0c3c1870525054e2688152835b060c0d64209830e0a520d8c183036106be0c181ae830b0614104438586f20e120cac181032910de212843688671094219415789a2055a0a7c4d1029d055626881548c8f133c32343f1899a0fc21f6c4cd07d90fbe26683ee833306040cc41938302064a347c7110d1d19de39186768d3f1ca434f46e98e361ba237fc7250dfd1c0639587008dcf1cac37346c58e5a1b12369c6d30e251b7e36986de8cff1c1c33f46798e0e19e2381c7150e651b0e38a86c2893b1c1424e47018e061272224c70108911bfe37f84489dc314bc0d9c18303653b7e083815189a2054276ec47509bb132c26e4ed78216058a72fc4d71cbd24ce24789329cb3135c72c4e29831638a2717c18d1c5d386e0c58e1a9beb06346fa4de9831a37a26f6c5291bd937ee0c78dfa9d9f14f46f34de5831a37926ecc4d71bb1376e26a8dda8b3706342cd41a5831206921c5c37b07150e461bd83908b9f10ac2e742ed831a0bb2075c42d01d5068e0c481a2833f06240cf41c1831607020e1c18b038508360c6820c89cf134c27344e589a61392271c4d309c5138626984e0837f062c0df41bd831606f20ddc18b037511062138440887b109c21e43db86fe0f6a1c6c37b07190e3e1bd838e87ff13541ff44e989a613a21d1c37d074508560c68214841f06341074213831a084a108c18d04210ff626a83fc88031354200440389aa100a32ac4d70ca9193626b864c8ca3135c32842a5831e0a92150c18f05410a7e0c7829e9b87063c6e14ec5821e0be20b3c4d902cd058626c816082c713640b1416589b20592327c4d70c9d194e26b86528c4317d43104e41831a39026fcc18d1bf1375e26c8dd682d313640b44ec1862e3a2275ec399083a0f3a75dc01701f5397e2fc8e5e9d6b186421d4ea38d8e1a4a078c129025a03c40384e6d89b239b2375c7110dd502e637083b0816b02d405c80249c93042c6e8466f82de0d32167c66f12620b3c4798ec5051e24bc1838e489d1b182c31b85450af61702744c4d1020605424a9c4c101de3a22337c9310cde123c2448eba8cdf3a3430c84d7059e254c2f783150c9a19bc30786130bae176c29a89390eba1d7c28584c70ad218f24a9c9311d1a19a426b89530cca25a2746cec11261)) (q (ReplayFast.packedGroup 6 0x39d40a84f8d977232ec11e8d6a9f17083c10a809504b53e262b78525048a160a7c3c243008602b27c1c24503413dfe2648392803b004400e80ac9ee3148c2938638996332c46988cd7043235a2658cf71043608b46584f719982088468b4b95972a335c5eb822f1ad12e567b88bc1045a2e527b8c23904663302437c66310dd3c8e33188549cab07340e98cba9b2f050425a4d238a4a068a68fc3f70b2d331e2358f22986318145e54bc98c0a348a0b1c16d02c503fe23580fe8ebf05ec75042a9913e157a13bc3711cf2115c30c86511cf6135c1818313061e0dd47c582770ebe3dfc5e4886b055224ec4e8813502ee200c0be8171140622fc25e8f210e261a4c077868913fe052c2648f87043a08bc7c48cac913b22743494bc984ee0c4c73d893b1efe09dc7c583751d560c3c7b883131cf218643288e7b179205c46184bc988ae186426b8cc71792347c04a8e54998f086410f8cc71e72365a5e4cbc91a3e08dc7c486351b2d3dfe1ba817104ee3e2c755830f1ee239ec7bf8c311a993dfe1ba81771cf609dc45f82771cf63e2c3af8803059624241ba82a91d5621ac0998edf0d261a241558cef060618640be8a03097a3d0408f8b4700e63dd23afc2771d560c3c7b883130c32194473d893b0ebe3df47c689d08ebf0dd40b8875e9ef70b844e8475f9cf218643288313061e1d7c13b8f8b1cf630c67c188be8ebf3e44692875f0fbf15d4123427786ea05dc13b475f979a08bc11b8cc91e7236823aec2371a750abe197832d114d09de7c583131d5609dc15782cd0fbe0a1c7b442af84ee0dd418783131cf2186432883610ebe1d74157825f12dd0abe3fa885d0ef2115c30c84d71efe3dec2b48635055e3e246184f7f8fea217449782311efa32a47c38c3181f227340778c309ef73df46944f398ad2149479c8e0c8ebf09dc1ba830f062639e41b08f7b0ebb1d7c0c4818d0eba32de66482191a491d7e30c86511efe34947c885590ebe32dc2b485b51b413e4610c821f043a33247c7cda1129a2f327bfc4570c32194426b8575048e3e241578bcd0c6a156411b8da09ef73e2c1ba832f065a35260b888a6855f114430c84c91bde3dea13bcf8b1d560c3c7b883130c32194413b82af1efa3e32157ceab1cf20c4c1878f8b04ee115c30c865109ae3dfc1578d110c023e243198d78855f0cb47b4427784ee0b343fa42779ee218643288d491aaa0abc675814d180609dc7be8d0c84ef09dc4b74def899217846f78e8a9f1b35246aa82e11a193dee65b801f1ef53e2e75583751cf6270418986190ca20c3c4b689b7125a080c1438f7d1a22198c19989bf02ea22c27c4cdf90aea0bb425a4f87899211440c4804b1c1a13c427a8cb69f0b0a1c6884d3992f6080c4e74cdb9a72086466d4cb78992186475285e1196e18da7c1c32f0672262a7bec575041d3dee2288f391efa3a9400c8f7a9f03198c4e74f7f9ed23dfc166892d040626da7bfc7df04061fd27b4c96d059a1fa265bc4511ed23a2c2918f7c971b32dc5c68219176932de111821d196d3df601080231d49068629281a09e7300440098ea4829b14f479c4145828a125c0a64f7b81ea00941bd843c9ef30124012449387de124c26e404b808e012c21e4f7789e2165a7bac1c30bf214f432a43e787ce1c2a17bc18f031a0bdc3bc4f199e321a4a7b4ce8b1ed210fa7b9cdd30c793dc614f85cd0b96193a7b4c04901e931be23f83ce8893099c637411189ee157205ac11101690ac67b482b087a31bc422440b5816a04440b38165022a0f424a6c04312993a6e74d8eb29ccf18947334f6f846232b27b6c4ff0bc5044609c811102c51b7e36f83849ed711ac25e86931be21a246ef8709028e0e241f084dc9ed309a43234f6787aa0fba778cea50c9d24de08289368e37045477846e9882a0f541cb871a87db10541ea83ed0dd11cc6077847102661cc2410c41f104111de20f84e688df11bc23b88169e1b298c2c589ae89cb3c34272845108a63a52786c4a509460d2c7868f658696193a76cc4c1020a3b627b1c1331d113d7e27f85829ebb3d740ab4731820e1cc476f4f57865e2302768ced11ebe3d5c687823917453d7e10c822f045a2e9a7abc22104462ee2768ced119762e2c1138ca69da33b445c4823319553d4e10c8231045a34ca7a7c221044a35aa768c21d04362e42760c4f90bc534766b78bc7044e347275dc00b1d753a4e0238a378a523832411c657146d11ce23988229c97040c3988e889b9312fc1ea80b90b5a1ba24b5c657104d25a608381050fa1208e237847b10450ed61e083b508cd2066235847108da20624aec82508ea299a1f3c6e707cd25464a8895b928e1974503489f8a36227a4a8ca050cae280a350c9d10cae274a186c1950d420c324a6c52504a238324a5c0bd02c1251e33186571409048e082812292870e0c1c4493782062322495c24b1c251ac635886b8914b0c3c4a6489d8d12052a3f2c1031e221a5430086851d6503fe73a8f5881f303fc00780f88fc714e40e147239d820dc22acc93102fa1562340c46d0dd11566498855912c6251c4b1865d12ce24dc452455992621c8c3408eab1ea615644b446818e463d3c42186810fc6198c3f24681926205c4498889d0d02228c4a182cd12d1228e331893a8d0303bc26081230d021a146f8870d1296228c4a181331d7e) (q (ReplayFast.packedGroup 6 0x37c437887090925055e19c81331dbd04be0978156886f03bc21b503181de276a817c011004203d21eec30920390ec61ee83b09477106420b8a3aa05b00ac2888198a057039c023c04701f940a672f90278742375431b4439809210e2812c23d19051bde6f886f6a047010407b4f5d881e0e5c0588f5c85db15bc1764f5d8666162c7ae50218af61ddc11582371a193bae1cb8eea9d473a8c172501f80ae009280ec4c3014a052a79ec4071e79406e0768e60a03304040a842c985920b4c3f94a09867a282280bc52307151b861cc841d0dc1405672f855ca02702c47a24ec9882a3b2220dc485083535161018d4487b715e41ed501189de165a36cc47d0db1403e16689b8a00f3774803500d8a8e2752805c5fb0c99106e20d84e0893302141d0c5190ab901860308024836b00243574073881602c424c4061823206d403980bb07420182804c40b0162055c7818498a00f18f431d85d91ba54016378849ca007010c7f445fd89f614142fe8fdea00313d427d855c9fff07dc71481fe9f8713ec1be850106fe3f0a7fec3bb077238140ff4ffb871a0e2c704803f0a3a07fa7fcce5f05513fde04281fc9feb011c7f54fb1840615f47d84bcf845e2f3a0ddc1bb037a01747274eef88fa1b647778fae9fe7028410a4f5f89e63d7a7f8c56f04253b960c4818d04a539f60ff81f70a723752592c3b91cf90e7629281a480f30e7403c83cc954b0d247724527991a308c08f8b24856f149c55242b5856e0ad423346538bf6194a7f7c44d09693fb6290852308813fae2928e0c81bb02ec06e4f3b816e3cea7f4c52903493f9e30c863c8ce313541cc86709fcb0d146ec4fa586663e927f1c31704ed0f661cc83d89edb13c47b64f6784060b92168c47f05a112662c58f66892b125424c4fe199863d3c68c4d939b3a34a416f8d929fbf0df421484669fbb391428c8abc978f2f1c2188b709fb7063c0c582c29fb3115c21582a305851d7610e875c9adf35946b7843118713f5e2188d708dc30f3c1e4851d07250ec621284bf0e0101be37083b080db01b4000806e9df3043c7964a93883a3be2271c41f09c6113c22983ff096205824a1c4bf12850276250809c864b0c945494cc78972331a7a7c2191e9d2576239895c9e8312f47a044398a4e10e27eac5351c89058e08581628577017415d4f87812a3e1a237c47b08dd3f4e04d820c9e27121c7654655822e3c4a0cbc181032d17362e584ff09f2165c2e686549e4b11ac25c8f249fa3042c7e84faf88fa3eba3afc4890ebd13960ba84e49d7b131c75e4fd182da38ca338c4270ce10fe625a809d813a0fe2372c3d50dc901c60b5810b025a39b40384fcf810a108a7e6c40308453f2e04085609f9311f42628e8a9f8b0dfc280837d09f6107c7e243c786f60df427d84f5090a10841e383c9010a157a7e3c5ef15e93f162ca83fc9f8716542014fc1896618f2248c49108cd3efe18983769eab3d5437a4fb385e612d2605c7bf1a5208c468647bf843208946ae47859f1609523c0c61f09691dfe6b28c0b04c234b21f3c4bb08120f541f38f588cc31dfc33386610f7d1dfe3d686590f5d1dde5db8bcf043e2e9225bcfb30cd2142c25b877e8e87123c214837d0be6043c23344b786fe10a4011801f1f7e135c13b8619068a0d2c0a084b50e86132425b8eab04ee0d2c1a283170ef61d343bb87850f0204d476f846b082e3cda7dfc65d0f213ef61a5827681ff03fc0a84fbb86f63e4a7dcc48b1e393ede2478eca9f6b0b9c1514fb38f12142a7d8c2871a310fb6331878887b302dc1ec83fe81730e5c2618479070603bc1c480b90dea1bb41f64faf898a10f221cc43907213ca62a98f288e2311c43884f618a6a15c42854ab789123962558c09b1ec12ab65588ab715a608b45564ab784362ada558caed156208845654fad808a3eae2918392936b26d432e865713613ea6529858d149124ae04a892a956f086455b4d238086348a552c04507252a8e04a820c953f2a7c552823115453e9e29c81bc94f73e9c5418a8b045a29ea7d3cfa7156208cc55b4fa7845e08e457646158c2a1a9a7d2c1371d113e8e28f81f5007a068a0e0c1f303812c26352867900cd2b160348ac38cf21a9255ec4f70b052ace165873094130cdc50441c18a7201640e04aa98a7a06f24dac9b50cc626ca53bc05b037529d6064837694df2af45378a7715d207240f08a7494df2af40e28ab11566073c0f38aa9161229ba53bc1c5038e076c0ee8ac5161229da53ac1c5157a2b0c5848a749f4301640df4b1180b206ea584c05915f714e40df4a97809e01a254ac04f00cd09ee54b8a9504da09ea54aca9515e12a5e54b8b1104d62bea2e3c5150b8e174a563c83d0cc22102549c33d0662232a298c0510a6109ee13f827b15262c245614a9584de09a454a8b09158d3e7e02881b29f3b135426b85988a6314c40d84f9b819e07da7ccc09b0b353d662358f58830b09840c282909f2f14f470d4f95805e064a584c4d509b2026c02d80c0957b2af45848ae903be2aca57ac48f0c252af655e8af503c62ac255ec1db03d22af268fc48b091e021a358c5690a7a347a1c7ce09071e00fc0ff41858d62061215dc4650c9a193c29e82bb03853e4e24084c90bba3a2a1dfc3bf0a3a00fc1c847158a321c5204cc0e5013200927c8c05b1ee939d6221844709ba) (ReplayFast.packedGroup 6 0x39bc3af88450ab105460998f411ca6054244dc89b1ab233ec0e38cca9137226c65f81cf1941226e0e481db19e1211626484271f2617746fe860d1ca20dec28e8049205e11742f885ed2096142c6ee8e0a8ec324e43b089448fc305dc1bb47618fc224c4755892d12721d843f08931108a210c0838277062e04cc07f8417126901de0418ead00ee049c0848f78908b3ef444d47e18cd224e23b1c4bd02663cdc75f47618ec2228c49c4761927217bc3b08e511d96122c4a78ecd0fc219a420c893112b241cc45089291292211425e87068ec33cc473d83170bb6175c2ee87630ec219a47a689311252257c755895920e625044508949020e04dc8048956a18f0b1c0828e8592a63a1475950c5a012102c2238f449e5b05dc79650c38032008c08d8fdea18333f40ef8ceaa17733b460282731a1d3f6e09984711fb506f60de8aa90bf2386285cc01f0046050424d50af8ba23a0a856c1a11c2e18e223bc17d08ed124e26084929c9704cc725473388121cca705c56b0c6d317628e8f0e8db7317410f90b918be16b462e821f19023174115857b215a085c85d4035806a1b6a63bc11f0fa9317685c8c5d0af6085c8578c71215a31dc7054387806a0e1a85fc2170a5542f6339806a9d2b038c74a4c778a3e16c463b50bb8a3e382a85cc231044a31c285bc61f0c6d42d685790aca16700fc7a54b7da1662df410c8b7aa16708bc10e8c5ca163087463a4b839706086c5be50afa15e08dc1158c70a15f31e410e8c82a15b2dfc5c2821f16f90be604082f89dff122c77f4f1d891617cc78e50ab8cbe2812851d0a31285195632a84b308751cc619182c70e6142a626080ef063a0c1c38950998be6123c84c8932871303bc1c450a7899237f42ee8f930c6e01247a550a58bba120476550a38dea1bb479e50a1862e3c1e2f78f06877b05f41de4437898210da719c1751c66114c84e4147898203bc0a3509f89163b2a718c5ef1c6142760ba8ea0a137132425a40f38912131c27085dd1f2637f40798b250c1913a60bc84e8a133183c2ed8560956f05e455b50979cb63b2a84ac48b0c25424e28e860aa1230cd42c686170c8d1c8e0998722a11f0fdc2cc4d3f831e062c15e4007827a18941a882fc8007001c00182ab041213b40d94b3f9a7e0eb459f508d86a239ea845cdf90ade3714109508986460c745085087831e06341805085916e0e0c45d508388560a8a2cfcd731aee167c6ba507fa0fe317a840c22b194d41fe638822316fd41f6087810b06a941ee26384e08c9b0d3c8268f7d0c9938f62b0855f0be638f27a7d07b1ea63d3c687507b9976336410f8caaa0f31204264810c9ff318647fc4dc381ce370c1a082a28def2bd428d8fb6888b111437b86869c9305ac724507782de13a283ac5f3058141ce1a28276a0e33974762803b01f93fb607e812a9ecf04d41848f6687f30d44783865108ca115c1fc8efc98d3017c0df410d8c76183430785371bb901de08680771bc12fce30f83110c79110628c860c887f3fb4220843f08fe3c3a36dc5130db52fc628e8390870b0f7c1d5838489d312242744a51842e160a36dc431070e1b6c2ea488b91161994331865714a12fbe32c897a88932fbc642844917e52fbe5f7826f04fa31a25f7cbf104d22fba837c65910d141b663f81c718d541ae28a803303312b0e0168ac300d141a628681989d2b0aac74a506783920662832c4b302d1048e1638122a0c705cc78d4edd88423b72830c1791d5d40d6085812d00e2032c09c816094db05ec75744e3883e138a1ebc3d70805222e445865f0cd229b2445d035149d03960728140897712e425d84bd1115417e0c4818b03ed2b0e5618196a0bb165c32640dd883a037282dc1771f7d416649189210cba2492491c6630cae248a7cfc1ff03f201640e14dd986a204f47838dd908ca2ac40b44e958d5219047cf84ed04110e761ce8259033d179e2f385e9138502660b6810b0bde3a5202bc12d0252015c01d8098a0af00f482ac51f0349414e0b683749e673ccc040872703ed3e46216842701f93dd62e4829e98cf00a40344b9198ce2e427aacf751f2204540b447e588e213043f28f55086d15de2bb82129f1b014c13381b0999b32e466681d31939319e6338f8d045a08bc5ec4f8d98ce2f0c11c8f8c98cf08ec11e823117712e466338b91171608fc7c64b91846a2e42633ccc3172e08cc66c4c6398ce30642188c62a0a3393c1d1504f86c20b246e5504d8aee083a825c0e501e9138e05e84e302e6128425283ff08c60582824c6250c990bbe177859aa08f09147f54ff3853a0a7c00b84f903853a5e26485dd1d2d15e62bc82109fb703bc7254ef982ee3be2249c0ef0e25110e08785f31fb50fc634b84930de2110c1f844e382e6138a04ec4b101390a5e2fb8296928711b44a14e2b8af23fca390c2b305de1c8471582149b93103c6e44e6b88e239aa05cc40b017141162a8860aa08712042ee8e9c8e53113c39450418a7a393281fc6251e5d0fbe05883eea07b14f42cb503b84b20e741294b91846e2e4281cc5f10c250b9e17382c4a06f10b421582a09d3f147c0f88e9ea06b19745294155882202c42c5849302a940ce79481fea01f01944ea4f5ba01e1fda1ecc41d07b1126e2148f5a892f10ac2f143ef8c9a193c2c283170926054c24b849b09ba1c3c1f744938d2e)))) (q (q (ReplayFast.packedGroup 6 0x19606080650e9a10240b184890f420b4c32b87a285a71d1439c84e50f360b4c26c837f0852131c4a7861908761e7c25a8793098203bc0988f151db21a0c2e886891da63a0a244c4090f121dcc3a64207859a3b6a0b7c4651e11058e3a684d9018217fc085816302de081c244866f0bf9081e0b7874d02c63f4420480c1040e1eaa0b7c74d1c92058e3a6840900ca1e84244816f1cb201943d180c102c6196c3cd416389b212240b785ff02c6129453644098e9a03042ff80650f060dec1be86670ac61e6c330813d0c3e25041a88f090ca21e9c264845108ca16142048dd102d2032438780cd0791158e060865900ca213c7de87a28183158c3a687f1098e1674060878d0fe2121c3c184e10e161ea483084210e761d1c3d280b90f4d1c2e7dd878c8b3b1e341de87f08183197c3c687f109a603043a187830e161ed439e8ebd0842253c399410189a60dfc21484c70f010306060870b0cbe1e62060c7670f0602c41b0801909f6007c2b180c10f061404385859d06ba04043c8470b8e161e323b9c4c71281158e2b1878d1d861e22387c7a50f523cf43878f588ed701943bd458d862e3d1a0a7c1030266053a080c58d0676304a032c10100ca1e323acc17d1de50afe25e82be830b135c0c2456389b61fc2032c06502020fb43af82dd0cae1d642b1874a8eb3253c32b82dd0026008c07b84c70ac61cf43dd80ef02fa159c80087b10a8e30822b1c4c709a622720c2cfbd1135058e0c2834b02c506167388184850b06ac1428ce48a9b34d468d822d196910f66978d15045a32ba103c65b0f7908160b5810b1d59019603286650202140428284fb09ea373a07ac37b0026008c26480f50879061608585fc80cb06143ac81010f5a004c27d84f5003208143d58ed50e760b541e387a50ac6021c2a68064840b04043d684db07d9061642981c502020b743c18501003e13ec3b983a5081e40043b582150b2e162c6a38dbf0406081c1028d89030a30540668c9892ab3ebc7498fc8929304dc7ae477382021dcc3d6485382021eb42a387738f4a0f1c1f647558cae1eba3a9c3530876045c83247519f2603f23a7c36f04ed1cfe3b98cbd195a08745c947379e6e3d1a080c1010fe11c2e30c85ef0a0213ec82e41019cc604043c1837b0e163e4c26387370e761ea476e874701721e9239bc17d1cdd1cce3a587bb01721ec2385c1011cde05f43d3410182021cdc73187f085f305ac17c41018a0a142427a850109f61c2c25b811d129e040439f84db0cbe1ccc3a5895712911cfe32f87bb0e6717bc4aa88528203136c080810510a617bc32f89488e17197c16e870b0fe2134c26390b90c322564854874a8e171e0c32f837b0eaa18647c984d70ea20b7439f90b912a6131c34487530e9e1c2c399495986f63e4c3dd49498f7a1e6408b894880cb01945ab4957858e3a124aace7b02b639ba4a7c37b0026008c07a8fae929317cc42949418c3e25024a2c34f1e12430a4a0c4d9027a126a49cc30f0c3e0dec0098505004613d431d80f51f5e178a44ec4e51137186485c485389a6121c7ef485183ea415a427c17112711fc6282850909ea14043f7c4fb096d1fb609984bd06ea0ddc18b8303113a3a223b9c773045e088c6884773977608645d4476f8ade38ba258c4a51f8110366ad86011b150f4642788510706214a096cbb7171e08645d24011802204b41a583d11366138c84e89ab090a11f44ce89af134602e442c43d1825a25ec0b88f1b1de6138c00883471cde427423484cf0cae260c4cd89a1135226b408285eb072e1ba421283d0802304b4008817106961fc43f68e6f0cae1fba096c34b004319744bf4011896210bc0858171068e004401082f9091e39dc206812d00f62c443b7903511ea226c82a87719fd218323b7c02301f900864be80210edb1d7c4bd4021869619644bf401186961dd43b98021002212c4217810b02e203f473b44b192f205c40858e6d068e0d2c26c848309621d9407844b186f63e4c2fe440d928205c40858ead096225cc20689768963101408581711d5a138c05e8161096204e41ff844f06fa01c43b6877108261dba4a0c94109c625ea4a0c10b02e23ab44a08999134e101c4cf4941880a41da49dcb2903a2327a3b9c6570ee517362e682a08fc707dc3f181fe85f3042c17c493986860c3c1b948a38de23cf23b0c5dd0c751cb630c902889bf07246ad42eb85d6137c32b893c8e5717747c9860d07721caa175c93b0e5a197c175472d914624c2329c3530ca513a620f84e889bf1d84263872d1262137c0be84771d42114470c84e7127216ec2da8c969273320c2d68c8089cf15a48088e228097012c51b44df8ec2131c39689310ebe139c13b84e520e6186432182eb09a6397c49c836f09be156474184271baa0ee4780843d2096003407249398c32397c2638567204d139e3b08e730ab2139a139ccfd181209cc693472d8c860bac39647e79fb60da4249472d8cca24ea175c84305d624d22b9c5690b2d0c56710905080df11b41c18407072e01ba175c8a30ec20bac75e84c7059e398c20f84210fce25844aa80b90e5a259a175c93105d60a2c49342eb8ec23c4c24385ef0c26146c26986191cde3af426382cf1cf63cc42ee8e5f0ab6388c7a1863d062a0bac20f85970ae6034c5408af307c62bda496c011205e3bba451c76106c2) (ReplayFast.packedGroup 6 0x2afc3188adf205a1a9436e8679007629f40348a95152101a656f818b085210b402d8091004a011456c8385018e2b6a020c3cd075a1fe201dc63115be0644051823d004f095c1754005884e10b400180fd0092009c318800515c5009e56c8a7d03222b7c11e83e304ae24d2002c42701f2047421680fd007629c40f0804915b2145c0018a7d005e066435186c30e3e180416c85c7054e1e4a001c0411f2100060e48427004e1a9433c80010a2e144428a850d15b22b7c5718add1f5a0efc53e8a71005e01440348067074a047c21c8a988003072401386a50cf201ac56c8037000229f400182ab159a063c0c0879114e201440024181800229f40c080cf15410606013806b15b200dc5488053000229f4352867914e20724213842d0ee6019c54c811d2045000e0008a7d004e01ac56c80370d4a19e434e86410d5207240018a7100a206b40c08a9104ce2b220c0ca7115b20016063806907562b6a001cac9000606bc0d684ed000a014c1048a91159a063c3c8400384ce030c548400183920004013869d0d521904352806b15b200dc0d98181000608e41328a9902860da4186426580763e420c3c14310b5000e5688003154100262ff82d880070de41b78125153209940d4845708b20b0c56682ab0006038c0c3800905ba014c71a8a9084cb10ac2168fb4824b109c216803b024906ce013806b15b200dc35286790392109c53880510ee6019c54c811d01f101ae352867900d629f4132842703660e3453883bb1de90e3601781c9084e10b4028877300ce2a6408e80f6836701ac53e802f039206cc132c03f009229c454c80510ee506ce56d86a50cf206cc2dc8adc8367109c1df8bf114e20e94028806880d71a9c36986a50cf20724213804504ca2b6c0d98add077e2fc453883a500560144035859d023a1e0c54c4265808a109c5928add056e0e342978ae3074a180c2a741b3884e3eb42d78ade804f009c0e4842704c900060e4842700021aac34f81b304cb145c288851515b22b7c5718fad14fa3e5411c863115a106ce00086ab0d3e009e8338027005600cc5388a990f1a2a82000cad5055a072421382650c821a740008ee103662b742759067006e00ac56c83bf14e100060e4842700020144833906914e2145c56e83bf15b11e4e81b8acc84cb2b5415681c90f2609940d7479395aa0ab40e484ed0f262b341048005035a09961328ac88f27115c22c81a9058a40da3c8c039085210b4048901e8f1b109c2168125824a03da3c1c427085a408a3c0ca9b023e29ca3bbc44b1fdd1dce0e5802b023e2c24833476b84362f62115c76b04562e8c1148bb8845708fc1158d0e8ed72f0c68c82271ad51d568108777043a34a23a6d0211ab91d2e3a5822f046e0874659474b8e962e5c10c8bae8e97087c1188b888e8b13bc27885948e7b374c5f9446d88da3aa21adc35520160d6a17ac2f51f651ce65e38bbc825b04b439c8cb9043a32a239cc22f04463432399cb7d20fd0e2e1c58f4321251bde7a68f308c9b0e5c39c4593806e164a0c2d073030901be25f806e871311c41c4450f8bf619321c2c50f070903762f786f680eb01d406e44a9885a1cca21bc471086d0e1e289838687b73f0c03242ed9f8a019204ec4a90139092612482ec84a3094469140a181420f6a2bcc0a10af11ce62368dc88e6f3ff47fd473388b23f62340c4bf0d010cae1958a08813317bc13b834912da1f8470c86f70c923f1c29a836f060602644538107062e1ccc2b080831e36211c39b81268e670dbc24787330626249a39bc0ed02a225ea399c2171e5a0aec799470f83e63e82385c5f10a722bd237ec4f703851b7e25e87368cdf21b418789d3026a0c4c18183170e16281436f8a070dfa123c3878a0108d619bc4e18e9d1cba174480d466f897a274c09a83031e421a4c344866f02951c3e8218dfd138603b408381508dfb21b440288450df91c2e3af8ef3100a1bf62498a008dbf136c4a3466f927a02944f94661900a03bc43646278cae19944f042978c4e0a5a12dcb9104b517f6617822316e1096e12d82ea8b3b047c03545938a2e1b7c0cb44df808a3eb46378f4a889308c411b8b7a83af08dc5c741cd839a075c59681e903ce2cd20ebc1cd165e33ac0f58cfc839b07340eb81d103a62d5a0ebc1cd168607646ad41cd839e075c0ea8b4c82cb07340b28ccd039e075c66041cd839a43040ed81e319e5073664e8c9b03d2328a0b2c1c7039a137a09dc3131fa61124189816502760832224c31300223f4c7be84488ac7158c685826f17f9158e1348267182d122611b848904d2099c5b54489974209bc5b343ed87da08c411e846f97362f1413e8b6887db0fb4204ccf51b1a09f460343ed845e2e7c1348bea85a70b4c20483ed05d5102664d8cc504fa2fd21f6c237170e09a45cc42d3998632941338bf882c737442328e8e8183123c0b68f2680cb058c03280c10a0213ec1f6859305a6102432b874a8813131c3b580c10f063abc26385ff0026008c4a780f712721ebc39d87a90b0e03bc61243ed80ca140427d8e590b2e0f1e2288e1880cb0194169c665018101961f682d30ed6019406087830f561d543a385ff099a0d3c3ca85e9020e3b541e3894f0e761e943d4846f072e109437e8f1487db198c06042d38182198c3b5907305a605f43de42d38cae03020b1c3ed0181)) (q (ReplayFast.packedGroup 6 0x101438086ff07a60e541f580af10c90eee16687c30ebe41ba020c04110b509ee187885c80830c3c42e836f00820f3c318862b0c660af41f8830f06260c0c30b827b1c2e0eec2148439095a11cc2558af11aea089411e886b1a222eec83a8df9012a044c08b8d9688e7385c0208cbd1576337c10f849f1bf212d409882e50d9a1a644359075203211ca256c5ff0c0a13ac2568cdc89d712ac6b984ad8a3614e42af44ab83b620e2214c33708e610a44354473a0ea045c41744559abe191466882311b490eee18982ea84f70af41dd886b0852115417586590c0a09ec2398d751a2235cc11281f1197909ee13d83c709a62152239c4731c1e127c66f82191a75127e10f8f6e88e71d743a581f117bd117e0068dc7146e1d2a1e3cdf9041e08347b6809f078d10a619a842902ea116632c885488ab35546d082eb046e087c5e68aa31a490eee15e81b71a7e0d842ee907508be043c08b85592172396c21483ba887335546d08231199110a619a833710590eee423820307763e121e7c36f079e21ac1f8865902fa21a2209c1f11c050fc63a7886c879f3ae483a43cd8706104c79242d99d3a3c7c307429f80d20b62109c29f053a13fc00d821284f737e41068fd3041e3df404f8f6d04f60f1e21384b4877f1efc68643bb9bf23f4c2ba820d04f6006c04f8dfb096a116483a43b387aa1a021cecbe104622e4a123c39d18ca08641178c79048e2e121cec6db048e11221b4c5391f420da21c8c5ef21290e361e38ea0870b040c23a86de86d3043c7628de10ac90d9e0839008862b197448340bf817e376a186c4f91c490ba617489210cba09dc49242e984ee248a173c41101620fc216dc41d0b2d04be0bb80811e6607dc28f81fc815f0ff41ff8585015e04bc32342d9853e3dd42e58ecc85af1d2c6618d1904462f0a0d0c12d03421d32160c31505850abe435830713a1084684488c90632234209fc2110af2083c09f84b4855b41cc10742a39b8e391a13ecf290c1909967e487250db1095e15682ab1a99093e12787d90fae1f72127c24f121a0b3448d424f858e1f5c487424d8a1a07946e041d989de2af20d9c5d70b9d06be28e83b308ce15742408390835b06b44c98665136106b633186691329066624583c8832b1494127872683272574239846b08e220a20c8c2cd058226fa0c3c5b50b4232120c0c2af11620cbc199896c82bb003477d41438902050c2ef860a8287147428d8e8a824b05dc0878eac81fb33b413e8d6c81f7094c76882ea812309547a782ea80db2d140ec8d6880d710b48414069891e3a72023c0150df9010622b8459058100fe55a81db160100de22b8459006d00ee00a859a806f0a4c16082e91ef900ce213845508963eac80b803f079d00be0f78fa0804f05740bf400980022aac004885100022aac215842708ae112c0138ae30a52184c2f14027804e2b640048aa1024a2a6421885d115ba109c22b844b159e184430189fe804f109c0008e051555002656780011556109c7028a7100122b740008aab005e2a6408f844b08b204ac22a804115b100265388001155600bc54c811f089611640958ac903ce009c53e803303e229f400480011556380c356824f15b22b7c1f187da80672afc02880291592079c004811f00ce19cc0198e95159900ce215842d08ae116415182e70541009e0008aab0a3e0024021824d1c1900260008aab084e10b40238ad1085a10ac25584ad00120bfc15082fd0682009c53e8ac9159e0d9c54c814310bd009e56480011556253456f803b00022aac0218ac9159e0d9c213842d14e2009c07d8a99023e1fda013c427085a11642258fec801310ac21682a3004e00cc53e80011556115c22c82c3001229c401e81ef073900ce0008aab08ae116402182c3006e07c482a4027806629f40008aab129a009a01bcac900022aac4a6803715bd00ee42880378b622b72019c42b085a0a8c56680011556028c0048a71007a0e740f78abf159e0aac5688265030e2a62004c06315a20004555845908962b3c004802f884e10b40234009953204ac0a1811f0f85001629a803a80032b3c0c88001157e062c0028ad115920d9c11681db001214e401786a30d3e1b0c35c8291006e2a441378ae1006600ee21584290a323d4201bc53915a22b241b384271c52386c15381f305ae29c408e811f15322a843c182530ab100be56481db000a2b441168193032a00bc2888ade80132b240028ad1045a0644004803384aa0baa004c009154100be2138037005e2b647d68a7c801300245388ac9000a2b441168191019e094c175400995ba2b240ed800515a208b40c8842700c607fc479800904a60eb47d68ad8804f12ac24f863c801300ac0ed81930d4a19e40008abf0b4a2a5c5708f97152100160008abf084e115c2258005153200ec53880091592076c0198add004e2b8c308860313fe03bc435402795422b240c8803b14e218c456f8231019e18c40134033884e07cc48280ef1071002601d8a71000a2a640198001157e10ac2138ac903b601a40f983bf0382241456c82a70a2e10c40cc8ae30d46146c36180090bc501a60028ac903b62a640198add20d21a8c3618ac915ba18141b582da8077001454c842708b2112c03181e1023e04ac3ea87ff00762b8c83584310d4a2b6433c806d074a3fea01dc0051532047c0f080330002) (q (ReplayFast.packedGroup 6 0x1fcc24988b082db270c0be8659137d00de000874f06de0c3c1898303006e04b40b689d30cb205f44e7416d86060c3c3a7800106260dbc01b812d02da211c4bf8bef0a561d7c0ba87e9114e1f944aa897882db0c0c187874f00020c4c1b78037025a080c0e0828702d907063a7833504d905b61b7830f062635546888af10c0241346bc8633078d04b64be8a0710d6274419a82030c2e04d417286cd0d3205dc0b888031f4a22fa01bc12d08260af46fb8036825b17cc30686131bee114c83a406b8382273a01bc5f31d720b12000c31305d60004135803706de0c3c1898aa3025900de01b822f00d504b62df80d319b501ae135836f061e0c4c39f8a8d073a2a3c1ca40038cba26fa000c26b061e0dbc09680030c6205b40358635000207145788cbd0e7e084c21f8fad03c108962b48e3680d7112c22b806b15fa2b945648aef0c1e18047bd41e19af230ec6b885150c0241ac21886150ba905b6001830f06260a52001c36f000635d40b682250e9e0c3c1898f7d1fa607846c6827f180d000e0b68225051a0dbc11e8bbb0e9e0c3c12f8bc50c8a274c0b8800311810a360b6822506de32f414683f10c8a097c662428d82da2e2c1b78cbd044a1d3c052825f198a19144f9425f861e0c4c7be422585ae089411e9080844b2e2c1128ba283c7097c4b7833112d905b61b7816d03c609ae3a7830f03c21d3c187826b13a609b61998171118109ae19a833f03ad097e19a833b136d078e1e98cbc83af05c4459416d861e0c4c551412d861e0c4c175816d1972075c0b68cb915d22b9c18982eb0002071418786350c6218b41dd8d61211630dc096906b01a610fc3528d591f5a1b746ab83870756033c5a141d79aba302c11e8eb7041905b60b6831305d60c3c0f1826d04be09ac14681d715460682146c295025a03145ff416d86260bac1b78b0708722c1431a816c8343302c0d0424993a6270c0b88f5683c71d3c18781e083af0a8c0eb41e192de25fc19b8d48834332a410f8cce82db0dbc1878313199210e46aa82190c5a422c692400182da000418788fe82db05dc187836f000209240f1816d10ba0c4c49787f503c22ba46aa8ae7053e18d4318862d09560eec0d08c37087e03bc4e641e18fea217449782cb05aa07844db89d1208603e44e680ef18762c7c3228c431efa033c2fe41e380020c3c42e8249060605dc0be81710fea273c459813303c6273442281c18cb227420b6c85d197a32e40b687f505960b544db89d1208603e40e089cc82db05b4459833f12dd0926000874f061e274a0f1c475020603bc15f868b0d0a04840f38ec6800305dc0004003866625fa000c0010e9e2014000874f07e20c4c49e8171118204d418189f3203a1a1c6f88fa512fd00061b78001000632f419b81e28447396c76641e382fa05c40edc65d117907060778c268007000c0be8314806f0dbc55d8ab9061e0c4c5c9873f072a0f3a001c313051a0baa000c31305d6185c1b783eb0c6a18c401b800302e2225c19b800104322bbc6bc8af1042610fc61d89051f5a3f5a000c839026a0c3c72080a30c6218d41b7830305ca000456b86cd04261a3c21f814b09822412001c3eb061e00dc720800303b608640ee80cf1671000e1f580370c6218d41b781c11ac22ba46aa8003066e30dc21f8fad1aae10c40e4c17111750706318836f039207840f181c1089a136422e8af115fe183c19b8472838318c431a836f061e000c0e080cf168d07067208331095a0b840e040038c6a000c10941c1887e3eb432281c104923f542068c3f1b16088c6be42499b22310c6c08601044710c44ff41c19f5a18340e08e9d05b226f46a88c350862353a0e0c48b1cfe2d4467b80590072347a01bc3eb0c5a18c431a836f061e0c4c2148455066e00dc09681db039207840f18249095a0b841118b8d17362c545e08a810a32070429c864505722f1424f8fd4895b339459b8d170002191428c81c10a72346c7ea8eb9093f3a742278e3c84932a0c1118aca806f37e41248777093e12ac0e480372116136422e8aff0c1e11ca01bcac100d600dc3228af889572ba4573908a893f076c1178a87150a422a22ac73f08aa076c1178bcc88ab2bbc578908a8853185c1b78303107204d40b88897066e1cfc10082e50d9a1a3c80e890287d70c3c1898455066e0a7c1f5842903b6127c16b86451efa363224fc23d044a2e8c3228f7d17890fae1878455053e0cd41f588f503c2033c5a782250c8a2cdc3ef8b5088e7180445f445586de0c4c21c8455073a05dc0678e9108e608c40ed8b6518ee3162239cb471876078463b4455879e08f46ba439d873a2eea214c171112d0fae0ed88f487a735d41128d10853f0f4c14f82a384622f3a109c62d06260a8a0ebccb9199e084c0eb43bb8c5a0eea1e9c29f1aba08f45db43bb861e0c4c84582a302590e5631a862d21150a7e60587df08a9084e65c8cd1199e087c3ef8ca8815f080c19a8f84808301041f8830f1eea38e4109829f05b237f4243885b10ba1f0c4338869020a02bc1ca4213861e010418982131be60fc41b7885b108621744358331077632dc6aa43cf845e08dc66f439582e220ba13dc1371d463c82020c31304f60fc402083311086185c1818171105e04dc79086930d8e0b941018846815f11ac25c8425066217ac30b84cf026e3c8407f86930d2a) (ReplayFast.packedGroup 6 0xc3c00080370006004401c8041017e1d7c30b86430626045445e83370eda080c7b38287015e162436586c706be1adc397810f024a0a0414186470cae06a405885e5140612a409789f70586123c84c84d5073e0ad208ac65d002102fe32181151cde197440040998b1234f201cc12d006e000401c8846802300dc000830f062605b40088847040605847558fd3055a0a547be8aa3041a078427b80150386049a008c16d0c3200dc000830f062601040088f2f1efa00e404c87e88073080c0b04011800600dc000830f0626004445f8039114d004601b804100020c3c18980110ebe0e3440187e91efa080c05f4011808200dc000830f0626052c008880300721fa20a5ceab006e00041878313138225b401cc2030071049e1f682d28023041c01b813504ee0c5c000830f06260c0c79086930d1200445018d39007300e405f4011897a05440a580ed0146049c00882950e6600f47f5416d80060004460866f06e904ee2478e9d021e397470a90748023004485a40af866a02bc14385891efa35da08ec3bf1971039674c860e808305b409d8041023a000c000830f0626039407c897901de30740ca81e118310656117823116da390461140e59bf2109c2648f931bfa14ac0ae80e51fe215dc54f84b482db000409d8041023a0c4c0b68733216a14ac0ca8f9302be306c60e821d16d905b600086db0276010408e884501f205b40af8c2282db047409d884501f2028c0008e6f000618c44a68fad02d906464fe81818cba28020b6c16d01de318c60e8219183505b645d87ed13f904ee020811d000600dc000813b114e25f40c08f691d5605b44bf418188f6010400188a70002080436d80370606323431a863102da25fc755818118fa124c725821d12f203b421f8b8082db1f9432c897b1de625e209dc041000204b405f897c825b0c3c189829500020c3c1898010817f1b6c6398c790c0218c463d404180020c3c189819100730a54008c1e1154600442248c65045e2e12008cc5f204a2dfa001c03700020c3c189813b0022080c001909d08a601040b04003806e067c09a83031f7a00e409d8011062e000c50386171ece1b34347901d13e1000e01b819f00023ef40018039027604540088203068e0c5c18783130bce05b430b81c91ece196409686c7059a1cbc6869091008208347be89f708c602fa0e4c5e70c2e3d9c09686c90d8e041416686c10e5e0ac20cfc03910d63ef432b886c827700041ba4115900a195c401403980020c3c1898039033e04ec1ba83470082078438281150fc5067e00083750022064601b8203000205861438c70807300041878313007204ec02c8375068e1bf4107415f92f2030642380ef0fd100e601b800109b20c3c189837503c60044101800901823ae40af86330c5618c424d8c7109b2117c3a580390e36140c12340c180020c4c0f180c1007239b405640c180021cca001cfbd006e0004187831302160584060905300220d1c10180410006270c0408b11050a242a001c75f0182414c008834705f22c440018285062905863af8fbd02c205b67de8947140d05864a3865d140504b64df89c30cb22702020c20d1fa6027c0b04037861e000401b88b30082273c7de806b8cba274a020cfbd1cde1a8201bc30f10ba04cc1818041006e1a4c344901d1391010618789b71d56274c32e89cf098e0ef432b89d0806f04cc7a48edf1fc6274a000c177006e0c3c096800106620cf40eb400182da04b403580f906260d842ac8037054e0104000836f061e0c0c0c88c49042603bc4e6861704f607220c8c16d00d603e401b82a700820c4c18780011be60dbc1668191033e047c07789ff03c62ccc1558b5283c700f47d18a370c19067e62282ab1859064601b816d06260dbc000830f054e37cc03580f90322104c0cf811f0b76315a0cfc3130002067c209803702da0b341b7830f054e37cc03580f903220d842ac8041164603bc4ff860d0c62383c0f0875d163106466aa8c3b04ae047c677819f168d05b6096831306c201ac2ac8037000214ac1b7830f06061fd430b8331047a092410982ab02da33bc6b88413033e35cc5a38605075a200c77f87f882db00dc11e836f00020c4c1b0806b0ab204b418787f506620c0c30b87ff0492084c15580f90a56064410e81e302da180421888031a12104c306424984f605c43e44191806e0a9c020806b025a0c3c3fa8331026a185c18983610ab200041b783030c62383c0c886870d8a0b9410e821f17c106463fa8135032108f601b82a7008201ac096830f0fea0cc409a861706260d842ac830305c61b343478191a03a1fea096c06b006e0a9c020830f0e9e0c0c4028a01049205c424988c080d700dc153804106260004295874f06de0c3c7c98955047a11a4241847f00d6281c502880513d2274c2f482cd099604140b8824911822c0c6cf8f21070a1a541d386fe80d70c4c0008037061e1d3c1b78303047a120c22984510a5625547c9806b054e37cc1758617066204b44008a030322084c13d8171117904b632c812c847b1324025c52b0095067e01e81ef033d084e6aa821f043a3e3a0f1cd79043a35e45f1821f129a36f20f0c20f041a13c470841c18eaa1d320b6cc3b16ea087c4a68c588097012c745403786260004295874f061e0c0c17580370082270c0b689c11f2626f40f1817702e2))))) (q (q (q (ReplayFast.packedGroup 6 0x39ec0c0907d0276061c1aa893300d2397c2e885db058604ac0768174830f18647db85db05f2123c2f78613040a3cd20bac8bd02ea273a0c0ce7b062e186479785ef1c920d3c4bd87890f0e22f44df8133020e27bc80489f70b1e16441114175826613040a484451cc104ee18389ce822f04ec761813b0cd2045c400412389fe165a08bc6690bde048c08b83530ca610ec259862302d20b1405e903c824711c42f78f090982186473d8f31062e048c5078135060e10d438885d11d96122c50b83831431048e0778471020a0b1c0918ed91d0a1a0c34285d11312377c36b828b06da0c0c31d8639094215a451589431452122c348860b0aa2165a09dc13b02ea06040c387cd118a04141638ed91d0a18647988ebd098e1744466841f1d0618dc18884e6830f1fec85487310fce42845054181890e17bc1a781810f9a2334455847101de254c09a83070516398434686191e623af426385d10e3216142028e8c83031fec85487e7064e26120bac13b02ea19a447041759cf60c5c3f38669103504ee09d87c9027618642f7813302ea3af4202841f0fd21ff41ea80b11e8a111c78241758cd2200209dce7b062e10bc3f381751d7a108420f80f9090e17bc217838b01de04ec1459085187905d673d83170fce19a445e414f8162431209dc8ad017222a2057c9ff0cca01dc4ed407380e63c0c0a7407790ce02bc03b90730301020e24680830dc102be057875f13f901de05780770ebe19744fe407780ee02bc3af8fbd030229a203bc0af0ebe05dc03b86430cba05d409d8fbf06be258c001837282eb1d7c32e865714cd01de05780770ebe233c5198987145e3aac1588a0c80ef02bc0bb875f13da01dc47488ed115e105c75588c702ea3efc4504077815e05dc3af89ed00ee26bc5348417057e04ec7df8a2102ea259a03bc0af02ee0b544f6818700ee03747988fbf05063df47d882ea80ef27b405781871d5601dc20b8663143e05d482d896480ef27b4057818704ee0c5c755875f0f6e1ee450e81072012297c03b817520b6258a0bac0a5061215f4101828704821acc35a86c50dd6125415e4077815e05dc4f6840502ea1234041839900ed061e755817713023c84349868905c63efc494407787b201da0bac417082a295a057c867015e064471980af05ba06442638175050a0ef432b882482eb064405789ed098e41cc0be8f1b08ee0ef47768405056a0cb416981751e7a061c379869b029e0bfa15acf0d0b0e16244d2417591da26bc1728f03056902be0c882b902ea39bc27280af05b228ca057c191057213940ba8e6f098e159c057832c830f195c4d640af93da13940ba8e6f09c60b4c1ea84cd0b3204d477684c3015e061c30b85871e7a2a9c802418787aa133420289af0b163cf455386ef0de212743738187092902be0ba80a5015d0ae615c8191098e0b8423b881e85c30ae4170819085a70b4c530432d94b6195c52c42e1898e05f41de8f1b08ee2954530854705a63aac3968a1b059a322a15cc191098e27b41ea82b91012233c081840b02fa0ef47508a3108a2195c51986191e0a02c44c342b985aa064426389ed05721f3c19683bd05c10ae64f68191098e05f41de8f1b05720cbc17f8f110d261a2417180ae865f23b452d8103129226ba15cc17d1d42114478d83e91d560ae2196ceab04ee201c18b83670fd50bfe32b88ea85ab04cc09a88ce83230b54839819085cb26bc0a78a6285ab219c4e687ff13fa0b547de818085ab27f423a89ed05fe22ec172831705aa0cbc13b8a2085ff3aac0c042e7894212bc31d42e59176040c20b86de85c704d41ee42e192d6209216cc65714610b4e32b8a6285730b4c15c42d7a09a3cba16ac331066e231a169c9bd13ca27d44bc8107129104ee2478e9d0bae04ea161c0831f9504ee2f98933021e123c0bb8ef91cee04ec1b48dc305850afe331865d14d50ae630c82b8857b0cb47b342b99eca22ea15ac0b11dd50ac60ab865d14660ac43318a3085633edc06e879f0f3a3cc42eb85851e9a0b9c51642a38806019214fc34f11150a6608183271e8d001e6ec8006851b19a44ed4285904e41cc404407780ee0f22141cf311f7e388a0b7c16f1ba10a06312813d09b20fe213fc0a105e9094e768825311e509ee021905484df217c3fb89d713ba27544ed826d81de0f32135d0310fed097e72d863883af129417f41c9887a075c11081c883af075c66a4257823a1f82124cfeb146e18e2123c00b002a02b211ec0cf06ed08ae5fb8cbb04c232aa114cd3504de300210ccb71162a047c5db421389f6070a100cd171782089c6b441e39aca2ef41138d1283c308741198d3083af10f410d8cbe839334bc10c8d6683530df41bf83fd00c906860698376833f0bac7a7819f0342086c11a8cb28343330c1148ca6833f3d3c7a9823b1fc1049609282ea832b03540fe40398072210a0b6c30f1e2d058608184370dea0dc46f8858c82a312fc236414b8992186c2ec863a825f28c443a8437101504b668e812d17ba087469b412d8466086c5d94127824e2bb454182271595049e0938ad3046629fa093c21d04362a2a092c22b024a049c10e876a824f04946998233175d049611a8237043e2e9a08ec31300060baa08ac26719cd02fe057800306ed02be7df82ea8083109c84d40378a0e17dc01282990b9d00460d0811c8007) (ReplayFast.packedGroup 6 0xcb6697825d1a010ca61a78f98864f085c10743238b6a0c862df8dae863f147c70e431d8b6a16ec6d94243848637d2149c50f0525098664881d318d500be29e802e822b0454600825d17f50456130811486372c741308b3a863307e429e8f9e85a70b4c6b585a11ad90c1e44788790cce2232180cd0719fe10c461542599ff2222a092c25902490bfe227840285fb396c74c8613089e150a0f5c1eb03a2340a0e7c1cf16a9079e0f38cf885f306241bd85551c11098e488806f122907a60f48b5d03ce366a0f4c1eb03d22d52114c22904c6098460842e5846236ca171c2e3165207ac66b42e383be07745ae42e1927607740e38b3085b314fc0e142d5874a0eac62e8daa85a716d4167c5a91b6d04fe14a861f027d0a5e72d8296858f14d438742c58a7a15d46fa878503860d3c2ca42c187be164a0d8c5231e1d0156299805503610afe5218a4b070628f201dc03b1dd10af615e831b065221da15ec84b063e216215cc4c71fcd0ad642b87c1059a2122158c56f1c560abe6e2821482cb29bc0b242a393ae0e0c4ea4167800239ba02bc05702cd0a666fe89da851f325413a8c7482330464338428d83be31820cec19d05d50a066188bd684ab0ed42ae41178982045a127cf43202e18da01cc31300710936015824c836717b40d9424189820e22108c07710f907360228b24813b129c04e41bb8bba41e20bcd05f20650526264872a828b135c4a240f583aa3a5205acf5f0c710046332824102923bcc0bc81491de605cc07a80b5055e05247398361083e02d40a280f5002208442028dcb04aa130c1278dcd1cae1a4c6f880ed13f21b9c36a8faf07aa0db41c085b507c9051605a8011138103d607a80b50cbe281a07ac1491de605e405a814900223bcc73984c508fa109c269836101ea372c1408edd083e0354066872d125a0a340dd8145039a300c47d88990162247a146c62508fa37bc13285d9098a109c269838f03fe07f44aa82bb1c9e1cf2008c0b5002202bc0a4828d051e197c23e80b512fa052426380b5053222fc4f8807309c2107c4fc4299898e20ac40e87d10c3217ec09984e1029e2082147c0b50cbe3ad4503428d9daa052212ac0b513e1093e05a88be848302d400889fe840b0c4417541ab86fa0dfc15141498cd202d450140f38bba17cc24386d91f9201247398b250c1502d60a480b501e6211405a412f8b3e16ec2d48dba816b052405a80111d7a08142f984c71dba107c45d81ab0266186409742058292398c0a48ebd098e02d40088edd083e27b445d865f14023cc410285850482201c40b881f1b9a3c0c79e424182663a2434b89e5114627d2097c9e513ea04bc4bc4205862e0c741918f071419052600881490cd2429485541ab8cbe280208bc4c313d902d632f8ec3002206ac4ac8a01084e12042ee8dfd1f26012408b80b51089045e2ee84c9084e136409e861f022e18ec31b83110ad60b42078c4430e8603c20d5c011214a05261b0828d13f904e61ff8064816b0be40b580690169045e30f90a6816b13641b08357027206ec05a8c6d0f2e1dd40d5875a8023081476a801081cf130408b40118cbe0904073801111e205244154241840a138c831820501ce0044753865f105627cc53280b914b9067e099813511a1052607781488273274c18c89c281cf08140088e63033d01c608584d9091e05ac03880e70272252a111c65f0cd226ca102c0110383197c3348a04833f3af432f86611d86108420f819f100a05263f38363026613040a4868b0d0a11c438983651d8d067e3e988e511be02e4473416588ce393c63440e78216123c2f98e5d20e2081421680e70581045e37c89428023004455b81170cd2280a0a7c64f062e053a0a2c28b051e23ea008c1170022200a097c0b1072e103c7a2401188e205140088117098205940e084c71d623b7418b812f0926234446e84350706238a097c011022e10bc18183071d0623442e8819f1cca04ba0e0c34f0289067e85482991315059675a814482c705cc32a4145822e200c08b904f01de00442608165126e058c7598edb0d0617443448e8306060c440a2814905d604cc05288e282cb045c21780f9209e03bc60f81730021058e08b893704220594249816282df377c4a14165822e0c0c1838a11058e42bc76c41639192255c46840118022045c1118165062e1f9c0b141659d62004408b82b904461cc40b1c66911dd004675a811705620d3c09e83510c4a004408b8f5502ca058c12080c903fa07344844165833e045c0088351209e04f43128f5502ca0bf418882551e1205bc79c80c503820baa0cfc2551e1202f42fc8de682cb0d840b281f911f6093c487828b06423552008c619022e004421d82b0802318641a88651069e14d400882b51bcd004608b904f06c20d4409e86191eaa421c17e819f0622004428f82551c1a02f400785cc802314d415e8fd500220b3a15ec1f7010a01f4800855d016a13cc0648dd705410ac615882b9218e088a15cc66914450ad605e82548483090474742b18cd228d2142ce190afe3a9213ccc0504f2343a07ec0fd18090a0e06181f684ab3c24120c35108ca3bf2111c6691051067e1a8813d060105d60ba8c88832309548018258830309540cf417586d631fa095c5b31acd045e08b8e63025504ee7c58090824713e4091412b8cd2045c24783610c32)) (q (ReplayFast.packedGroup 6 0xa429880510d5e19e4033811f1fea30e217ec37701a60c720e7c113039e0ddc18e80cd022a0b82145c5ed096d0a1601e828a83d718342eb8a370afe1fbc17e406d80da07ac6764113850a0c74066811303a10b166b283e11acd09e6162827b04f200f403a82491c3217e42fa8525031215fc25b427984f20d4e1a98d6d0b4635a21a9c5a90b7636d20f5c06d03d509e613d8075058a09e47fc833b06460bac30c8e5f1bd6062412f8369083a019219dc27b129a01d2191c5a91a6a08745ed4279858a01d46768d6d04f22d141918bb91ff2071429886af0cf20d741d283a10a6e3862191c3231ace031c069837705090b16445833b06a60ddc06682c486d72d64590843116c50da670c846108a206240d483c904be14aa1a9c279136909a606a837683d707ac59841e796e62f4c2188bdc839f073c0f3424384f2090c10e826886530f5c21142c586460b1213dc27b0652064407d433b822a26d2134cce704d234d2194c0fb04f60a0c142431d863a0c8e2d385bf1ad90c766b382c58b5236c205ac5d7016909ee16280fb04f60b82171c52108810b8647c86630cba23ec79888fc858b03ec16281ca85a7396c08642c5819e0a3e8368c60850b04540e8427b822a0314089427999da343c13a8d6c838f071c6768e551ad1072e0e582e119d9097e2c082848447396c77b41d1835a3cc4095c22306a5040616b8fa680eb040403a82d303a204ac0f8851f1c3e107413d8ecf024908a602e87e2812308f40b2407582020b4c29e812b0316096c04882c501a2034c820828f0aea3b3c00c807504be39f431c41ed801600f457d81e483d308a413c41e583d235a46a981ed168905961718cbb168a07946b4403f82ca00fc575431b86362d120a6c32902990b5e29c8afb00be0b5a17ac53d051e3932145cd1f0c2506862fd81bc83233e6c1bb41018342096c0c8828b05ea064408081fd0342049416985531c9a39a42cd801f06750bd60d0825b03220a2c0c881fd02020ddc17a80cd02550bd60d08191024a036416985351bd610746f341a18202068409542a994060b34400428b83ea0742080c2a902020494145819105a607442ba85350aae0c7215bc4b505ea027c2cd4101820200444ee8011055b198c4ef42a98516064415682a905a607440fa85530aae02442ba84b70a0a0cea154c2ad0256031c154819103a2156c2ab82d30a6a04ac08080110516108c7c38115056e0c7625b850504bd0ade2c78352855b0ab4068812a855b06440fe888b0c3218f42648639056e06440e28e5f1baa0ab47c3812b018e0b02156c09105a637d46f38217083a0c8c15642c1822a06b2156cd6b19762d146b38d6507560b02154c1f70321074e10b82ac82570c8c0958d6a822b045485d41918322074618e83691ad506460e882d30a6a0a2c31c85d70bb60dbc0c841d185a614d4154406d80da074c0e88b5c83cf33b40f38b30839f0dac0e881ce86d72d140ea8d5283970b840e58cba86bb0144633415b82b605fa1a9c9970cba264a1a8c01113ad0d1e41d866910790cfe0088970866f23f432e88f8863f0d1c00889190cc6246a183c3530022246432e891c85db004448042d780ba38f2147c53d155206fc00a834f0b3509c61388da9075e2d62138c3a907562d72121cbdb173a09d45d3413ba07e0b5a089c28f18d5040616981010226131c31e861b0c3218e46b5828b027614a41b482ed1ec104ee1698113098e18f430f813a822704046b583690226090c0808d6b05160b4c29a86390bb6175c1b981910ab609c42c784b684e3108c0954113820235ac1b482d3048614d4726809106a20b4c29a8e4d0122049402185950a020404687859904862bac576828b0ab607c467686390bba18243038f3f1aca0f4485d827107f6031479d80bd1ac6119c1bb811306b909560bf8c7e842b0d3c10a4243820235ac1698255060e090c31c8255020235ac7f38eab099237b46a5831f06d23fe40f88d53055633b218fc86f10e10c1e19b85ad0b6635a46b38535063e423c726836c8487222c31c81011ad60b4c2d68d691ff2095418385b31ace14a429a855d077235941f18bb903e2090c19f425585a6040412a80911ad604ec839836b1c99095631c82d3012215d40808aeb1ad62bb4145888b0b5a16cc30c8d691ace14d47fc889f1baa12dc1e185f504aa0aec0fb436d83e242ea0e5c1cb16890dae29a83698b5a35a2121c243018e42ea080c10106390d4e563883a8323064431c428b83120634048410185a614d4258828b06a60d44048813b067604041b943538c720a2c2eb889f05a6156c1a98fe7098e0dcc048812503120db41b583690e8e3d34211832286e718e42eb889f0a6a06341b7c575096d0d4e16985350b2a39342b881250c7a131c1b6836b06a60da61b4837686db16d46ce435390fe1974441428b85a614d431c8dd506a6186431e84c7051641cc1bb8365024a0da6069832286cb15d46f383d904290a2e19f828b06c721fc331888086a718e416985351baa166420e832286a314d413d9055024a004c19d4347907e20ec333883c867f215c426866710a90cf67918856832302440c890ac867706342ba825e866f215c22c8858827702442ba813a810f00540068086855f028413f82ae838f0cdc0e381d319ad0cde64f81df1a050cc629a853b0c250cbe01e90570ee1) (q (ReplayFast.packedGroup 6 0x264451d893e810b004433286691121020603a800f129a03440fb40558c5e0bfa007c067010201d402a800e8103027c03a80670ad204e4033807501c6003402a81ad013e164404483fb016e02f405d85250312135c2b48e2303360a3c21585050bea052c01280c10102021419b40c181be05fc0848467091a37aa04fc07500ce15a404f85970a6a046c03380750ad2027c2cb8535001a01540d68f89022a032c0fe409f801a01540d680e300ea019c2c883f7083a04541d08f8903f1015603a80670ad2027c09c80c101f6063404f80e31cf6186403a80670ad2164402a80b715620bbc2c081b304f21bda02ac1131cb60b9c02a83fe8183027c03a80670ad2030409cc597026314d416240c180ea027c00680e300ce15a42c880c1006f02dc05e80bb0b2214940c48e7b0bde18642b48e23033609e472d86f705fe3cec01b829b06a9009e72d8ecd004d03060c4811301b2396c0fa860c813f01d40338569013e03042cb853502373f3c0fd40c1813e003437d81f701aa020403a90b31f2605d2050c15b08cd027e071807500ce15a404f85970a6a0da204fc075001a019c1fb8f89022a25c4045c0110cd22152018c5251c45006e2b485351cfe165c1fd8198801f07e40fb853509310036007800d00ce01d400d8fd50589006e00d800d0589006e007807500ce14d41d0808503ee038c03a80670ad241cc29a8597001e0e841ec859b1d56390c82d8217010a0e940e2800d129a066c06c801b006233b46878b4517720d7404580290cea19ec05381391c0a052c17c40318b7e0cb200dc075129a062404283a5038a0d843b385551e76052c70281930dc201dc07c8453003617446f680eb0262057c6238e610569006e6b7830103ce0a4435d867706ba0daa007c0e3001a01d4033801b001e0b1473485690a6a390c73f859709160d9407d80ab214a08f4370400f858a3aac73485690a6a003c2cb401b9cd215a417183711c4600c40c881f901f607dc7728535000a29d471585970036026e1ff862f00ab113c76540318ad20ddc0bb837106920d2c2f78fb909ae06247c48e09214a01dc16280f90a6a00c402a86092186396a02acd6f060209746968c33086234da018c0f901820c8a00dc4d70c920ada006c07500ce038c02a82db0ad2026c2cb84230a76399c7fb811b038e094c03a80670ad2026c2cb84ef01c614ec733805505b6108c273905b1fee046c0e3833b022a166c00686190142135c04f804107263aac27c801b054a24ac296807701ee178c0f38d6f0b7600c208dc0751f12046c08a80cd06ed046e03a80670136015416d84231fee09a204dc07500ce038c02a82db09ae15a42c883f707e60fd420e829d06da071c04d814906760d2c3258649068a0d2408a859b041e005400d801f013e0ddc0bb811b06df374c020842b09210db603a806700aa0b6c14e83f71f120454134c33b04d201b219dc8fb0cc623e216dc5690a6a0b6c1d0405581c6015419d83698722108a129c0c71f32094a19dc33b00aa019c1fb806701c6164473480750ad23aac00781c70292183431781851cb5003e2c885690a4a003a19dc055053b06541bb4149831a04543ab400f831206940078013053a3d3472d862080ab019c03a85690a6a165c1fb854501c617fc20283610c86107473f8e43038a085c7df814900ee05dc06a8737103207dc82f8245022a03e43b38e5b1ade0c0414886bb0d7a19b438180550cd63d6438686e312ea3b244b941b584aa16ec64840e3836a038c1624337819205d2071c33700ea06d407181fd03f201f482380cb022a04aa19bc0e3036a0ddc0fe80d5058905d60ba826e864730e42df8c4e81cb396c07240899f120452018cd69181a02240188c0c81c7038c0338075044a423c1624261818e0b120c1cdad16b60eb46d340e380ea038c0c18f8304c1060e0718307036a060c13482c48307038c1838183036a01d40338569064603ec06c8f9d0b3216541f9853b06e2183430986290c5e112c15b4323836a0b140698315992216ec63f42c5858a16fc2dc8d6881c706d4071807485ff37742e78dd2858b359c2dd8dac85170a2c30585d7096d098608a8336836b01d41128066830701d40338fd520b2038e0e38525038e01b401e81a480a703241308c7e8063340c6d48d9518a2060c0298f8d06f200c407181b484f708745ea426d80221f644898911123209b448b4139858a2ee2089c37d06fe04e204dc2e91c8a071a033c11300ea019c2b7818d04f6026c7098de9209217d42fc828f8b0212da13dc11300ea019c0d5856f031a3864752889f06a5090e12c81c7063d07ae2b7818d1d4a41246f4413f8ade04fa089c35300ce01d47c48112839f16a45ed41138226073c134831c839f044c03a851900ce15bc0c6888b039e156c2a9831d0846032c12141cf82260c1c18e80d5051d044e0fb81eb0396044c033818d063a01d428c837702ee03340d581bb00ee01d428c81ab037603e40e783150cc108be55a8aeb045e2a2213cc505096d07ae0e581f7060d073e62a85a91871044e0e581f720b1019e13d807500ce00f413c8525031207ac13d885100cf073c0fe82790226073c03a827b0a4a06242ad855306ee019c2bf831d08460334121c1ab1bba396c74c863b0c1e128417f4067839e09ec0e2807505d60cec121832319da35b45a28bb91aa6) (ReplayFast.packedGroup 6 0x3c07d8de9000e1dbc006805b0b02009c445829f029a084c0f54027800a001c03a800f01f637a402d88a50fc5003e0068007000a016c007888b0c32009c70c900b05b1009e00381f100ea001435882c4803309c40c1400d800e00340f980270009003603a82e3000a001c0c5800d1ffe07fc0db80311cf63cc415985690032390a018c005001a3ffc00381b703fe01d4171818b044a00c42b78de9096e09e414b403181f6031c18e401984f2019a006c015001a001c00280751e6215a429e80370b2d003600381f100ea00341a94015800a01d41b88377018a003c7ff80fb068237a2007c377000a033400381f1058900362b48e3e8017030c0f780fa800b00140038031004a01d4002800b04a2001c2b4853d0b2e3e840df8019002a0594006831f001e0ba2006c5690a7a062c00640158ad2146400a4031801601d4495800504a2001c1ed805303d2074417089b5012214e428c8afb1f4e158402e85f3091600fa00fc28d1921005629e818b1faa005473f400b80160014003801f004b068470c401f803e001444580750016001c1a982e30356062c29c8561091603942bf856f082603ea00fc371001606ac002800700ea007c2b7872106a6062c29c85191c8a019c2c1401f800e01d40f480fb05c214940f681a48017001c002807505ea03ec2928e230a7a06fc005903a802b1074549848b02261284169400f8a7a389c5544005801e00140d58007031601d479886191c32097c805853f003e06b40e181e9002a384a00fc075000e003c0028e190a7e062c0d5825f05d61184228861920163f9414a81c30016005405680591da2036429281f10a56160c03c832880370a8c4ed400580ea15a4003853d001e165c30c84d70316006c00f800512560a4c2c08245051e3a94215864f004a18bc15b82b107e60d3c06c80591dd1007e27a8278800b003c30c80750ad2001c0c5801f0b020014778401f80ea00c407d8e4303fe03441624005801e001400d81ad00ea15a4003853d0b2e07140c58217051e170c0a5801f129a3eb405580a904561dfc0cb869d0c8200942e4803b054e1d4c03080e1009a0824643404d819e05fc0418e7c807708ac29e81c51dd20c64026805907420e9403640258ad214f42cb82e70c422a4c15983a10631007e07d81ef1c0a03643bf841d010a0ab415f401b801e001c29e80750ad2062c73d82e300360a4c39080670032007c10a81c2803701d41718569000e14f40c5827900ea0b8c2b480070a7a003c00285970df617bc0c5800d1cb6088c0dd81f11d9a020407d80d302e90016003800f00ea15a429e82770c963aac774800b0032017c00d80590316165c00b804d002a41cc01d8fbd0c320aec26b81c506ee05dc0a08025129a091c0698319042e374c00283a1035e052c1d28ebb00aa08ac3bf806d95860c6a02ac15f0645009607d80d90a4a10741f9836f1c45006e8398eab0316003472d8f291fe61882007c075000e0f6c029800f125607a417e81d0801f01d400383db00a6003c01281d90035009603a800707b6014c007812b03d216042b7888b031606ec01280550a720d4a02ac18b1d32396c00682231d723b340f984a501ae05a40bf4025831615bc2c08e99048a1c8403384f90a7206dc0dc870b2066184c1ab807d08a60bcc105802501f203aa007c95100ea001c1ed805300aa13dc2b7857f001e03ea02ac07505c6001c1ed837706e2014c02a80fb0b061c840c582e31d3205c403384f90a7215040db827d02f2184c1af862f01aa112c226840104fd019e74c8e5b05fd01561ed805303e20d4a029c18b0ad214f43a2830d0a15006e445800f01f60b8c700400f831606ac05a852503e207bc28580d90ada14ac77f87291f99003672d860c800f003c0068075000e09441218075001a003c00382510036071c130892b022a23e433488f6803701d4071800d001e001c30c80670a32015403680c300363eb4022805280db019c03a8e4300ea019c006800f000e01540898e7f0a6a14642b4824b022a165c0458a930ed2128411140559cfe0944051857b01a2073420e81cb1f260d1c0088913123224541f3891680a73dfc3b04007801e00340038259063e01b4029800f001a001c12c831f038e01d4292806d007a021a013c0c90629001e003807500ce038c006800f01120b1404e8e7b0bde186426b85690a3214d473f8e430b2e122c77280b7000a009c161807f20763e6415b82ef028a0152013c5690a6a006c06f837b004d0226003807500ce038c26b800d001e17bc73d80d901b60b1428c85351cfe390c16183c5076e3b9400280a0800f003c0068075000e096418f81c700da149401e80cb010f068c12282c0800f01d403380e3001a003c04485ef010e388c292871501f6123c7be800702fe06d2043c07500ce038c007808906d201d403380e3001e022404f859107e6107404d80bb00ea3b942c080e31cf6186400784d700ce15a415b862f051612dc310848f010e0bba05dc00f065e03ea04dc0750b02019c071800d001e02242b4806d0135027e57585bb1615026e7728591083a0a2c247848104da0d1a044c5690a3214d473f841d078201947118ee5212d0206250809a801f019c040813101020b1403a80670ad2165c007892b001a25340408e43015602241418114811306b437d8f0b1f26022c4c9898f131a)))) (q (q (ReplayFast.packedGroup 6 0xc4c0398371062e17fc10b836102663d8c249816100761a4c18580a11bbe1b3c368802904821c7433e85130ba617140518701011a029a048cfbf02e201c403788bd062601cc1b8831720b60204038806f108a01dc4008fdb120e0b2c4df408b86263efc1b8817106bd01ce038809100e225441898371062e3efc0b8905b00e2020403786190f0e1e244df8801055222f44bd89ef1fb601cc05789f70992052c31e808b0b22097a054c9e713de05bc349408180e201bc434407182fa3efa037c31306e20c5c7df817120b6198c04084db00de016405484c90296211475581851fce1e2c0cf807104be16446e9406fa0b6198c26d806b10d6429402c80811f7a211c43184bb10ba01bc3e14081a0e602dc02c8e97010102de83984db00d502a642289508147377c344814707620902050c1331e323d8a01dc03b1ec5027e3c7865d0f0d01ae035886c813b354c3028d688137132480340919d562542045c619062618f40c28dd2811337747b940879d2e410c1af40858aa640e201dc1030d2a1a1401d407d80160dda03dc57f1ba63a64822405780ae208c51a4071917e27044f889f906ce25f2037c82f082e1c1a035c65d10d1017e02f88950cba224202fc6630cae224a02dc2371acd016602d830f0fc2016c037907300b20204026805f00ee1974402897f08d61d8c19c841108322acc4fd89e90df6242a02fc06b0cba39a402f406f914a016a035c65d1181017e331907311e1016e02f805b0cc6274202dc05f00b601dc0358e7b062e17bc30c8aa508d601bc7db80dd0ef21dec4db896f020e175c0aa86f7139501be23589b712de1fd43b18ab3083223fc7dc89c680d7017c02688b280bf017c02d807700d60134235866300e209dc037831712d21b7c20b89f080e3013445f406b80b601dc73d831708d601ac03781070dbe104420b84190ff627ac4f18ab30df6240a037c619154a12f44b687f30e0e105c4dd406b809a1f2407788b9082e0f3466388b70ba2427a02dc06b00ee016c02fc4db0006416c175405b8cba198402f813509b6000c40282eb0626016c4f9405f8cba0134460405b9ed61c8a026c04d00e23924037404d809a01f402a404d809a01f4008877c809b198c026807d00e200440c389de809b136c03e888b05ba01c402d848f02d6042c793812900f6017c1ab804c80bf008c1bd875080b7042c0b58e6d09b2017c3a1805a810742944ed40598cba270a02bc65d00b1000e00180568103136c4ad407180fa0044156807d00221fdc0378619087626e485289db00e201fe20b89d680e301c408280111d363c9466382cb0ba2240471882a280fb3ef4037c06f00f3004403ac65d13c101c600880ed01de0a62037c171017d00e6203803880db0b247ad406780220af2030c00b1d05017e08780f080b7110c03840598cc628e202bc3090009013608580571dad00fe6208d7f0862363a01bc13301fd00c67be813a80170474005400f8a9601ba005c03f00160c0c0078ec31cc6429473d83170061009e00880270f9500c6008804d13b5009e01b88d7017200c2007ced5098e00fc005861900220c0c76e872d001e39cc779847d1bde107c0b982650c62016401380611b4616d46ad40598bf6186400889d7116a25c44ec8133029d003e2638edd0c32004405780f900b6019c02f8059001e0e0c0368027049e312a036ceb1062e0132007c011001e2352026c011009a22d2033c4c71dba1cb40b18027189a018680689de809b124c3fb400f8022203c0078493059a013202fc01113bd015600889c4809b38ec509403f8016186401f817d0eb2131c189838d1cde11dc27386371eda165c2778ec0807f131c8308edd007e002c30c8f2f0b0a3af420f90a5080a218c3e1886110ca219c25f847907063cf401c86ef0af6377c2198636807f217c332886a80730e0c25f804c801b39940a8400b801a059c005400d807200444f0800b1d7a131c01c801109a6015402e9061083e0d4402f8f930bba37f407980491e9609948258b250c6e050c01f861f06b20034097405f80220c0c4ed801100b6017c09980e713a9017e46b864d006101762638edc80ab3b0c005403990da197c42f400b823a015401c80110606291452984c720c23b7440a8a3f001629347398ef3083e05cc52488db0dd204cc37786f30d121a6c80e8f1112620c44513400b80223b7451f9061102a2914077801100ba138c524800b21450176073813311b5015608e80390022015202dc01101de1fda02cc01113a900e601c886a809b0e5c37240398072013442f40558cae2782029c13710e5013632d886c807f115c2f88de2807711c40778120806f236400888368063234c0088832804f3d6c6e540258266232a00fc4f102210036195800c802b0f6408c400f820604cc26080ef1d0e3aca006c3251185002e7d48994800f0ebc562824c800b001c00580051f2e009403a800d14ea003c02d8afb14ee222c18380c3126603ec6f480c9069a007c12a400f9c3614fc02d8afb1f2e0a14012888a801b001c00580051f2e009402d8afb001a002c0f28306801b001c002800b1f2e0ddc066831c8017001c0028075001a003c53a888b0316002c065876f029a06a412f400f800e003400a888b0c320aec0028027018a031c03a800f03fe3ffc29c85190aba195475682550b7e323a013c00500ea) (q (ReplayFast.packedGroup 6 0x54485f816b038a07c41d083a5005b034407a81e3005a04b4300803502862dc2016c0f51502042c09380d10c5e03dc070802d0ad60bc407840f58b5205bc5d8402d83c62dc45da8b15173600b407a8051217905be2d4821b17b5038608580f701c2036c0e7416b82d605bc10d8bd70b4a2f6a0b7cbb10b4a2eb20b5cbc10b462f120b4c13f02ce2eea0b2c525029b037405f8057000203ea095ca81045a29e206ec0dd0ade0b8c528802881bb15bc0a680dc821b34bc13d8d6680af015c06780be80af2534014811d00fa015c1718005023224ac0b24057821a3aac03e811d114a015a086c92b005205ac08e812b06ee034c3f1810d02d105ae014811d05c6046403e800502cb00a41bb80d30392169c2df816482d307242dc8cb082cf08cc10d8ba882cb15341108cc482c71b6c293415b8a420462068cba5176e086c5e5409d813a056c119822701a21814686409d813a0a0410e8bc91a61056e0ad8bb704362e920adc15b0c0a057e10d8bc082b718145d641558072217a0a9c069000905460348370804300844bd803900fa25c2010c091004225bc01484db0006211a010c66312fa39a401040398022054c30c80690cd21994434886b02a2131c798808b083e108431e858510ce219443188610af600e20a9c0110cbe21b20a8c0110cca3af4435408181023e4a0a7c4070765022e264808a829b074c01440b7831e172405b4149817a18f20a3c4a303ad051651f80111109050e092810f1da105060a08d84826f050c0a28137164d051611882351651050e5a78b2b045a2d7a0a0c23b197d04de11d8b44823f2f9c11a8bbe81ff22040268a4e81c303dc085821881770154184830510bd02c608f80d88107122c0704071882e104403884170822290203fcf310b1e164405d8eca80d3002c034811d00c901a6334811d00fe05140268141026601a40058303040a222c1a780b1137101fe334811d00ea04743348083028a01340a0811d0cd203fc4dc8107026601fa07fc34f00d101fe73d831700fe03fa058c97102ae1a4c344901d13ad01a608e8669055a19a408e80750cd204740a687f70286051c09b90a513b6052425c846b1cf60c5c03780ff09ba041c38489b91be201a40a989710bb6175c05880c313b1053608e866912e2051c08e81430cd20ccc0a4838510bd052608e866900fd051e0a0804d028b19a408e885e828719a408e89c48283002c45e811d0cd222d202ac05510b904fe6b18bd1043a34aa009c01305d5012e10b804a81c30384175402980520baa018c217006104ee10b813e816b085c05a4139842e390a062c0c505d504c610b8e2c825f085c124401d842e0072095c217048d04a610b81d88243085c551411f842e1dba08dc21709cd046610b8e228227085c7e94111842e28da087c2171fe9043610b8fdc8217085c7d14109842e3df207bc2171d2503ce10b8df481e3085c6fb40ed842e069a075c2171bc9039e2bf82ea81cb085c70640e3842e0832056c217015902ae2c082ea80f702ac1754049898a11f40058dfd0bba3e4c0a580e3013218e4024861d1e9601ec168408981120baa071c00b1ee217847e440e18b0201ea06fc23517d1037603e895081b7036c02fc05f0466086c58940db81ba08cc11380da81bb086410d8ba5023e2dba06dcd0d023e30ba068cbc1044e345a02fcb15044e2cda02bc02905d6001402b830900bd032608e8029215900fe064803f046608d45f28bed08622de201fc03f047e1ce2065c1d50a6103266b781e7046e314c6d584311b71026e6d78cd50462359a031c063192631841188c7e8027004c04d40898026022203dc01300f500560098014818f004c07240c58026097a061c0130ded03060098f4c817b004c6ee40bb8026396a05cc0131d4902de009850a80fb05f403e40a980be000c02b40a7814e335c1728d68814f029c116823b1b0d029e67182351981028e6c38d69047e2f0204fc8d5002220d204cc00b1d0101be037811d00520bac04f82f704ee1e3c281818d09fa1d942ca8203066a026204fc02905d6063404f878f068a1d943bc82870406343c1848740813f190c04f865702fa39bc3c540a189de3dda048c33f108d01964ee801110d1008e009863905c6131c243810c80271fc40098065083e39ca009c0130a02141428484fb09ea12dc04886570046131c0c287b4812302843d9402381421ecc33287a6802713d427d80a10a12141428084b700ca131c20d855d0146029c00887ad0f4a151c27480a106f6004c01180f7012202bc077838318b5029e05087490cca1d1a051c065098e11da050c7f100ca107c75e40918e76004439a408d84961afa045c6190ec102061bd8f71037501ce852805880e30044444406f8efa00443a0406380c608b411d8c8280c7317c11a8c648077089c6884029807601cc7df817120b601c403780291e3a200445e808100e6416c422807706260dc418b807100de018a014c07320b6211403b803b1f7e05c4038806f011a022c16e8801117a020426084d100510236040807320b6211403b831306e20c5c7df817100e201bc2f78fb9100222f4031c0ef01523d8a01dcfbf02e201c403788bd010201cc048904300ee0c4c82d806f00e2200407780f906e20c5c0b08fdb007625ec48385d100c60a240ea860d0f022a74614889f05ad00a604080ef084a) (ReplayFast.packedGroup 6 0x20a02cc001214a084423585ef082e18641f78830806f0004011804d006e019473d83170bde12f430c807100b2290404f898f02660342032c0170916005202cc41700b2000402688b480b3000401180371cf60c5c00b848b214a17bc25e80030b0a186409980591322034400a8a4680b312f473d8317026639d47ac87090dda37fc000801709160054031403780b20192001c00100b2008c30c8ee71e5e402c18b8363148a03fc50a84170006236c0838037015d01663318058807b00e40324017807a005c01c866300cb00044ef40598002277201ec00100c9005e000803913ba00e401e90a5002e00041374017800200e451d803d1e62123c00a805906623cc409180a1069e17bc2b98de7002e03a40714059800217bc0128ecc807b0004011402988460334201401580de01fa001c001214a277a000c07d000200f40008f870029000603e8003109e00a40a8806904ae0084143895100d6021c07c807700b220040778001019501a605f8345000500660348018819701a4065404980d20122004c069001100d60348034805b01a401640f380d20432028c06900a103c60348126813b01a404e40ed80d204da074c069028d00ee034803a813701a404d40a780d2029a051c0690145004e034801281cb01a40a540e380d23f9a070c06902290376034825a81b701a453d40d980d22e52063c069113d030e03480fa817301a45eb40b580d22f4a054c0691a5902660348d64812301a431e408f80d22d82045c06919a50216034818080f701a46d6407380d235a202dc0691acd014e0348b16809f01a45a2404b80d234ba01fc069167500f600080690962000c45280690006187c01490bf007a0bec076863f099201dc815803e807b01a40019073068605b431c84c90ba201dc01e806b02c2016412b8800808f08cc11b8006806301d45a7402f80d200bc02d8bd4805f08fc08f40059b0a08cc5f34003800a00040018f8113a1000e002885d000601cc4e74005800a0004001c0690052000c31c400580d200140148309005e3aac0de803110d2198c435403180d23aac0148031000218e442d88631eea00842be8052805f0004034800500520c2431c802f016a176c037806b10d2218c2f780c3082e15f401080311f72108c6a2402f80d200a4054802f1d560054089804702420424042402f80d2001401483090679005603480150002060200ac069005204bc02180010249000e03e895100d617740018059139d002e30c804b0719001e0348d6b059e01a406380db1a0a14f400380150a3e01a40058004802b01a400380db1a0a35ac0488db3011600bc00a80d9024a3b3c20f8004802b01a406985bd1b5d001e0348d6b19b2060412d80f3002a36cc0ef8c9300d2024460780cf01a62d7c6d7804f000d005603480db1a0a060412d80f300f63b3c820808f19b235ac0638091181e2c3458782c716be013c0ee808b01a636bc04c8ac31b5614741c98c5d0172040433880150451036e0348d6b0122303c1338020813301a416a409180d2024403483211ad502460668c92811701a4649404b80d2131c04c815b1fcd010603484c900821ddc0258aac804b01a401186190bde39ec18b806f1e5e175c2ed80c1011612ec0aa8011009a02440128063116a034673a901280c700444ec402b80d2018a003c02b000d032e6208c390476309a052c0b3011301f400781548017002c2638148810b021424480fd047e11ba042c563081101e61198b1a80eb08d411f8b14808f038c023832680a7080c6c98d21055633a201ac03503c20802024c04900a608cc1138c7080a742c463f404997062dfa01dc13f007605a2013c427092d009601381350049009e0298830802f40dc26b806f01820a8400b80e90745008e0e08075001e21fa00dc0690c71003e007807900222772007c4c720c2003c06480490046017475e8e6f0016004420f80d304b615ec4ea89db13ae053c4ec400f8092008c07c805d00160044703800f025e010c00d80a513ad006e008801b16ed003e024805d001e0322011c01104d5003e037800f033a131c243800b010a008c2eb8088801f3af420f84871cde05cc013811700de131c0058011004617442eb85db001e022408185f10c261514065891704c6244a065c01113b603bc8078e6a8093032403780488193189c503865f13bd031e0c4818d0301026e04d8141046a08b467040818ad202e2028c08100a102fe00584c700023f9a059c0570c3201bc24385ef0c261c547978e5f0ad2031a016c02d045e08cc11c8aae804f009c04f405780160ae2007c0570fb2203c406800f1021023e2ba856903010026004808f1512086c540408f844e0874575405780ee204c00887c6807b076c460402d825608ba000c02d01ba02fc02b802904ae05f400080a5023a03ec29280e5007a00a40a1800501b61fea000c0bf01ba015c0be82570052000407d81430a4a039401e800501b61f0a040c1e3043a08cc696403b82ce00ea028c1e304362eaa01acbad02be2f5a016c029025200d40a680c902ca04640c4811d010201dc05e90bf038a294406e80bf00ae0dc4068816b01ea042c0f8855b17462f140f18b15173600b42d38275019601441c18bbf0d5e19fc047817b013203843fd408f884603341f48b69011e02ca01ac14d02ca00a409480c90232294408e80dd00ae))) (q (ReplayFast.packedGroup 5 0xa406a8ebd09c200f4225813b0139007e00380231c123e2402840159b062d341d58d7c800b00a4015801501ba002c0118e09003e001401d810b000e01fc0148038800b0ea41d6800501aa00c400340158052005400580cf000e0214021807f010a00a408890b68017002c0014015812a0052015cedd0005007e00f802b008e026201dc0a3008e037c05c4031806201d403c402b803e011c11f8d7e8053131c001401f977a2f9411a80b4802f35ec1d68d82801302f409840078012001c00b80450a463eb400e80ad011a024c04b8129017a010200bc01702a5006676e8022802f001c09480170012034c005ce6f001600da00bc019000e41ec2428487074100560758090800f00a4011801f000e002400a802b1c1216dc00b4029803e00a2015c00700b6026c10f8f87009500a67718152802b008c00480ed013600541d78c5d014d007e004801f01a6001c2be8029015a057403180ad012a058a014c009008600aa00fced502a500560768007010e005a004c1530012015c044400980e6030c00a8e09002a008c0398009006a013c05083ad007d005600a804c8013013400480158842054a004c04d00e600240668048801301cc06185250012007c528400980e6027c06b80c31d3e038401480c30a4a00240788173004a29442b58015027a0564033803a8053035c02680730186149408c8a510ada029401480710186043c795403f80a6087401f404d811604e403980f3011e02040118017009a0eac050c0b5043a02a2040c081013f131c0a9408f80e642fc061408b80e6030c85f801880e702c4039856f02a610840118a511f12148c06c85bb009d020676e815280e714642b78a50809f013c0408072810f026c11883ab011502061d6809880330f2c00c8022805b030c06d802d027501a602b80610a4239e40408ee680c71f14008806880030004031400f8002003a041c00102a901fe00080ba80fb000404f405580020152036c00100d901de000835a80e300040bf406b8002275a034c001101d01960008a2480bf00044dc405980021f2a028c05f075a0142026c05f009e16ac04740398c3e024201bc001019100960128002805f18640639014804b009403080570a4202cc0b984e3071a048c2f1402582e63bca011c001005e051401280230022221c0598002805f199401140258cbe008e00089d48037000c00082ed000220ec00d883f0166197c420401b8002199441d401780b6013c1d58098802b00044c9804d109900160178005000d000e01c800113ba01bc0008023002e00dc1b1848b002a0004011803706c621e420b884d0006005c091887b00b24234012801b0236) (q (ReplayFast.packedGroup 4 0x3c05984c71dba008c39680070bf63864002805701ce02ac030861900120b7426980270562000400a80b3007a151c20a8591083e02dc6cc807b05be350a004c007001e0d3c02a40018002000c005803d0012131c008801b001a015c2bd858b08160a242a485c10e2e1bb479e80188023001400583e9000e00341a7861900c2015c7588eb50a42039c03b81230b2e397c29e85e31ce60654779400d806e002e059800e8013001c00884c7001e0d3c75a806500fa3b540318edd020625240114007800e000c2698009001e02cc01e8005098e018402b86190a42039c00584271de639cc072806f00d2004c06280c11cbe14f41578edd0046151c83080cd00da09ca005c00f016602bc02e802300c2174426380110016418402c8063001a055a00ac01100d5002e08280610166174401e8207015d0026008805e800f00940074005800a00a40018edd014a00bc01b4005800a002c00f80d3019e001c0d880450a46137c019845b073600740148008800f002c00f80cf000e034c00283cb0046005410d801712562cfc1d483af1679005e003801504360f2c011892b1a8635041d58b40802b0f2c01180150056005c5a5402b87520ebc5a4401587960054011401f800a007c014802c803f000c02e802b000a3e2400f80348057000c26980050016) (ReplayFast.packedGroup 0 0x4180210006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20726 : (runProg 6 (evenMask 217) (s20726,get4 s20726 0) p20726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h72 h78 h87 h88 h90 h92 h102 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4986 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R (R Z5642 u26 26) u90 90),Z1042,Z1042⟩,⟨Z2047,Z7098,Z2047,Z2047⟩,(R u64 Z3065 64)⟩,⟨⟨(R u72 Z184 72),(R Z5154 u78 78),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1170,(R Z6054 u88 88),Z1170,Z1170⟩,⟨(R u107 Z2271 107),(R (R Z7338 u16 16) u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3432⟩,⟨⟨Z512,(R (R Z5342 u26 26) u90 90),Z512,Z512⟩,⟨Z1518,(R Z6534 u92 92),Z1518,Z1518⟩,⟨(R u113 Z2516 113),Z7533,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5526 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,(R (R Z6922 u16 16) u92 92),Z1731,Z1731⟩,⟨(R u126 Z2778 126),(R Z7670 u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩,(R (R (R Z4440 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5039,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,Z5697,Z1100,Z1100⟩,⟨(R u72 Z2093 72),(R Z7183 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z239 65),Z5216,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u90 90),(R Z6242 u16 16),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2315 109),Z7405,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3491⟩,⟨⟨(R Z587 u16 16),Z5409,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1577,Z6755,Z1577,Z1577⟩,⟨(R u113 Z2553 113),Z7584,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3849⟩,⟨⟨(R Z931 u90 90),(R (R Z5563 u87 87) u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1828 107),Z6956,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7744 u92 92),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5087 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,(R Z5761 u102 102),Z1119,Z1119⟩,⟨Z2206,(R Z7234 u88 88),Z2206,Z2206⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R Z352 u87 87),(R (R Z5246 u26 26) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1409 u92 92),(R Z6354 u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2336 45),(R Z7429 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3575⟩,⟨⟨(R Z665 u78 78),Z5448,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1599,Z6813,Z1599,Z1599⟩,⟨(R u113 Z2617 113),Z7613,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R (R Z4138 u26 26) u78 78) u90 90)⟩,⟨⟨Z986,(R (R Z5595 u26 26) u90 90),Z986,Z986⟩,⟨Z1880,(R Z6977 u88 88),Z1880,Z1880⟩,(R u56 Z2863 56),(R (R Z4907 u78 78) u87 87)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5118 u26 26) u78 78) u90 90),Z139,Z139⟩,⟨Z1151,Z5840,Z1151,Z1151⟩,⟨(R u107 Z2238 107),(R Z7298 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3274 64)⟩,⟨⟨Z406,(R Z5287 u102 102),Z406,Z406⟩,⟨Z1477,Z6438,Z1477,Z1477⟩,⟨(R Z2482 u128 128),Z7475,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3653⟩,⟨⟨Z772,Z5493,Z772,Z772⟩,⟨Z1625,Z6853,Z1625,Z1625⟩,⟨(R Z2677 u120 120),(R (R Z7650 u88 88) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z4346⟩,⟨⟨Z1003,(R (R Z5616 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1956,Z7012,Z1956,Z1956⟩,(R u126 Z2989 126),Z4960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5006,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1065,Z5653,Z1065,Z1065⟩,⟨Z2051,(R Z7132 u92 92),Z2051,Z2051⟩,Z3092⟩,⟨⟨(R u1 Z195 1),(R (R Z5165 u78 78) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1208 56),Z6066,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u107 Z2275 107),(R (R Z7353 u16 16) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3452⟩,⟨⟨(R u107 Z542 107),(R (R Z5349 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1527,(R Z6552 u92 92),Z1527,Z1527⟩,⟨(R u113 Z2520 113),Z7539,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5537 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z6933,Z1771,Z1771⟩,⟨(R u56 Z2796 56),(R Z7679 u88 88),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R (R Z4452 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5048,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,Z5720,Z1104,Z1104⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7203 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u72 Z276 72),(R Z5226 u87 87),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1361,Z6296,Z1361,Z1361⟩,⟨(R u109 Z2322 109),(R Z7413 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3498⟩,⟨⟨(R Z614 u92 92),(R Z5425 u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1581,Z6784,Z1581,Z1581⟩,⟨(R u113 Z2557 113),(R Z7593 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3868⟩,⟨⟨Z936,(R Z5569 u87 87),Z936,Z936⟩,⟨Z1849,Z6963,Z1849,Z1849⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7777,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5103 u78 78) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,Z5771,Z1130,Z1130⟩,⟨(R u43 Z2225 43),(R Z7249 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3252⟩,⟨⟨(R u72 Z384 72),Z5255,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1420,(R Z6402 u88 88),Z1420,Z1420⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7445 u92 92),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3593⟩,⟨⟨(R Z694 u16 16),Z5458,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1605,(R Z6822 u88 88),Z1605,Z1605⟩,⟨(R u56 Z2646 56),(R (R Z7633 u88 88) u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩,(R Z4180 u78 78)⟩,⟨⟨Z991,(R (R (R Z5600 u26 26) u90 90) u102 102),Z991,Z991⟩,⟨Z1885,Z6984,Z1885,Z1885⟩,(R u113 Z2928 113),(R (R Z4924 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5122 u26 26) u78 78) u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1155,Z5856,Z1155,Z1155⟩,⟨Z2242,(R (R Z7308 u16 16) u88 88),Z2242,Z2242⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R u65 Z446 65),Z5298,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,(R (R Z6456 u88 88) u92 92),Z1494,Z1494⟩,⟨(R Z2486 u128 128),Z7497,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3675⟩,⟨⟨Z776,Z5500,Z776,Z776⟩,⟨(R u64 Z1638 64),(R Z6889 u88 88),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2708 113),(R Z7655 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4382 u87 87)⟩,⟨⟨Z1007,(R (R Z5624 u26 26) u90 90),Z1007,Z1007⟩,⟨Z1996,Z7027,Z1996,Z1996⟩,(R u43 Z3009 43),(R (R (R Z4966 u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5014,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1091 u87 87),Z5660,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u56 Z2057 56),Z7142,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u65 Z221 65),(R Z5184 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1222 u8 8),Z6118,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2294,(R Z7365 u16 16),Z2294,Z2294⟩,Z3460⟩,⟨⟨(R u107 Z551 107),Z5373,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u126 Z1554 126),Z6620,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2529 49),(R Z7570 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩,⟨⟨Z883,(R Z5545 u87 87),Z883,Z883⟩,⟨Z1781,Z6937,Z1781,Z1781⟩,⟨Z2830,(R Z7685 u88 88),Z2830,Z2830⟩,(R (R Z4468 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5063 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z5740,Z1108,Z1108⟩,⟨Z2175,(R Z7217 u92 92),Z2175,Z2175⟩,(R u126 Z3202 126)⟩,⟨⟨Z320,(R (R Z5235 u26 26) u90 90),Z320,Z320⟩,⟨Z1385,(R Z6304 u88 88),Z1385,Z1385⟩,⟨(R u109 Z2326 109),Z7418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3519⟩,⟨⟨Z618,(R (R Z5433 u26 26) u90 90),Z618,Z618⟩,⟨Z1585,Z6797,Z1585,Z1585⟩,⟨(R u49 Z2588 49),Z7600,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3885⟩,⟨⟨Z959,(R Z5578 u87 87),Z959,Z959⟩,⟨Z1858,Z6968,Z1858,Z1858⟩,⟨(R u56 Z2853 56),Z7784,(R u56 Z2853 56),(R u56 Z2853 56)⟩,Z4620⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5107 u78 78) u87 87) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,Z5782,Z1140,Z1140⟩,⟨(R u107 Z2229 107),Z7260,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u72 Z392 72),Z5265,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1431,Z6414,Z1431,Z1431⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7450 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3603⟩,⟨⟨(R Z747 u16 16),Z5476,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1614,(R Z6826 u88 88),Z1614,Z1614⟩,⟨Z2662,(R Z7641 u88 88),Z2662,Z2662⟩,Z4232⟩,⟨⟨Z995,(R (R Z5605 u26 26) u90 90),Z995,Z995⟩,⟨Z1889,Z7001,Z1889,Z1889⟩,Z2946,Z4934⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5135 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1159,Z5978,Z1159,Z1159⟩,⟨(R u43 Z2246 43),(R (R Z7320 u16 16) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3328⟩,⟨⟨Z489,Z5311,Z489,Z489⟩,⟨Z1504,(R Z6464 u88 88),Z1504,Z1504⟩,⟨(R u113 Z2507 113),(R Z7506 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩,⟨⟨(R u72 Z811 72),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z6905 u88 88),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2718 113),(R Z7660 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4402 u87 87)⟩,⟨⟨Z1019,(R (R (R Z5629 u26 26) u90 90) u102 102),Z1019,Z1019⟩,⟨Z2021,(R (R Z7056 u16 16) u88 88),Z2021,Z2021⟩,(R u107 Z3033 107),(R Z4978 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5024,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,(R Z5682 u102 102),Z1096,Z1096⟩,⟨(R u56 Z2066 56),(R Z7173 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u65 Z231 65),Z5205,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1296,Z6182,Z1296,Z1296⟩,⟨(R u45 Z2309 45),(R Z7389 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3465⟩,⟨⟨(R u107 Z558 107),Z5377,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1573,Z6723,Z1573,Z1573⟩,⟨(R u113 Z2549 113),(R Z7574 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3829⟩,⟨⟨(R Z907 u26 26),(R Z5554 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1815 107),Z6943,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2837 u87 87) u120 120),Z7718,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,Z4512⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5075 u26 26) u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,Z5751,Z1112,Z1112⟩,⟨Z2201,(R Z7229 u88 88),Z2201,Z2201⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R u72 Z331 72),(R (R (R Z5239 u26 26) u90 90) u102 102),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1400,Z6318,Z1400,Z1400⟩,⟨(R u45 Z2330 45),(R (R Z7424 u88 88) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3546⟩,⟨⟨(R u109 Z657 109),(R (R Z5438 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1589,(R Z6808 u92 92),Z1589,Z1589⟩,⟨(R u113 Z2605 113),Z7606,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4080⟩,⟨⟨Z972,(R (R Z5588 u26 26) u90 90),Z972,Z972⟩,⟨Z1875,(R Z6973 u88 88),Z1875,Z1875⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7792,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩,Z4676⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5114 u78 78) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),Z5804,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u107 Z2234 107),Z7268,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 Z3270 64)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5271,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1437 u26 26),Z6422,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7457,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3620⟩,⟨⟨Z753,(R Z5483 u102 102),Z753,Z753⟩,⟨Z1621,Z6849,Z1621,Z1621⟩,⟨Z2670,(R (R Z7646 u88 88) u92 92),Z2670,Z2670⟩,Z4276⟩,⟨⟨Z999,(R (R Z5610 u26 26) u90 90),Z999,Z999⟩,⟨(R u109 Z1931 109),Z7005,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u126 Z2978 126),Z4942⟩⟩,⟨⟨⟨Z177,(R (R Z5149 u78 78) u102 102),Z177,Z177⟩,⟨Z1164,Z6042,Z1164,Z1164⟩,⟨(R u43 Z2251 43),(R Z7328 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3357⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5335 u87 87),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1514,(R Z6482 u88 88),Z1514,Z1514⟩,⟨(R u113 Z2512 113),(R Z7522 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3710⟩,⟨⟨(R u72 Z821 72),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6913,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2726 113),(R Z7665 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4426 u26 26) u90 90)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5635 u26 26) u90 90),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2038,Z7078,Z2038,Z2038⟩,(R u107 Z3042 107),(R (R Z4982 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4988 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1044,(R (R Z5644 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2048,(R (R Z7108 u88 88) u92 92),Z2048,Z2048⟩,Z3067⟩,⟨⟨(R u72 Z185 72),(R Z5156 u78 78),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1172,(R Z6056 u88 88),Z1172,Z1172⟩,⟨(R u107 Z2272 107),(R (R Z7339 u16 16) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3433⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5344 u26 26) u90 90) u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1519,(R Z6537 u92 92),Z1519,Z1519⟩,⟨(R u113 Z2517 113),Z7534,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5529 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,(R Z6923 u16 16),Z1742,Z1742⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7673 u88 88),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,(R (R Z4444 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5042,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,Z5699,Z1101,Z1101⟩,⟨(R (R Z2096 u102 102) u120 120),(R Z7184 u16 16),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,(R u109 Z3145 109)⟩,⟨⟨Z247,Z5217,Z247,Z247⟩,⟨(R Z1305 u90 90),(R (R Z6248 u16 16) u88 88),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 Z2316 109),Z7406,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3493⟩,⟨⟨(R Z588 u16 16),Z5411,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1578,Z6756,Z1578,Z1578⟩,⟨(R u113 Z2554 113),(R Z7588 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3854⟩,⟨⟨Z932,(R (R Z5565 u87 87) u102 102),Z932,Z932⟩,⟨Z1833,(R Z6959 u88 88),Z1833,Z1833⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7759 u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩,Z4552⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5089 u26 26) u78 78) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,(R Z5763 u102 102),Z1127,Z1127⟩,⟨(R u43 Z2212 43),(R Z7235 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3211⟩,⟨⟨(R u72 Z380 72),Z5248,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1410 u92 92),(R Z6356 u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2338 45),(R Z7430 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3585⟩,⟨⟨Z688,Z5449,Z688,Z688⟩,⟨Z1601,(R (R Z6819 u88 88) u92 92),Z1601,Z1601⟩,⟨Z2626,Z7618,Z2626,Z2626⟩,(R (R (R Z4140 u26 26) u78 78) u90 90)⟩,⟨⟨(R Z988 u87 87),(R (R Z5597 u26 26) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1882,(R Z6978 u88 88),Z1882,Z1882⟩,Z2893,(R (R (R Z4908 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5119 u26 26) u78 78) u90 90) u102 102),Z141,Z141⟩,⟨Z1152,Z5842,Z1152,Z1152⟩,⟨(R u107 Z2239 107),(R Z7300 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R u1 Z414 1),(R Z5289 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1489,Z6442,Z1489,Z1489⟩,⟨Z2483,Z7479,Z2483,Z2483⟩,Z3654⟩,⟨⟨Z773,Z5494,Z773,Z773⟩,⟨(R u64 Z1629 64),Z6854,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2678,(R Z7652 u88 88),Z2678,Z2678⟩,Z4348⟩,⟨⟨Z1004,(R (R (R Z5617 u26 26) u90 90) u102 102),Z1004,Z1004⟩,⟨Z1962,Z7014,Z1962,Z1962⟩,(R Z2996 u90 90),Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5009,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R Z5655 u102 102),Z1076,Z1076⟩,⟨(R u56 Z2052 56),Z7138,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u1 Z200 1),(R (R Z5166 u78 78) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 Z1210 56),Z6068,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u107 Z2276 107),(R (R Z7357 u16 16) u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3454⟩,⟨⟨(R u107 Z545 107),(R (R Z5351 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1541 u26 26) u62 62),Z6582,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u113 Z2521 113),Z7561,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5539 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1778 u102 102),(R Z6934 u88 88),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u56 Z2797 56),(R Z7680 u88 88),(R u56 Z2797 56),(R u56 Z2797 56)⟩,(R (R Z4458 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5055,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5727 u102 102),Z1105,Z1105⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7206,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 Z3191 126)⟩,⟨⟨(R u72 Z285 72),(R (R Z5227 u87 87) u102 102),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1362,Z6298,Z1362,Z1362⟩,⟨(R u109 Z2323 109),Z7414,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3500⟩,⟨⟨(R Z615 u92 92),(R Z5426 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1582,Z6789,Z1582,Z1582⟩,⟨(R u113 Z2558 113),Z7597,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3875⟩,⟨⟨Z941,(R Z5571 u87 87),Z941,Z941⟩,⟨Z1850,Z6964,Z1850,Z1850⟩,⟨(R u56 Z2850 56),Z7778,(R u56 Z2850 56),(R u56 Z2850 56)⟩,Z4572⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5104 u78 78) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1131,Z5774,Z1131,Z1131⟩,⟨(R u107 Z2226 107),(R Z7250 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3255⟩,⟨⟨(R u72 Z386 72),Z5258,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1421,(R Z6404 u88 88),Z1421,Z1421⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7447 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3594⟩,⟨⟨(R Z695 u16 16),Z5459,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1608,(R Z6823 u88 88),Z1608,Z1608⟩,⟨(R u56 Z2647 56),(R Z7634 u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(R Z4188 u78 78)⟩,⟨⟨Z992,(R (R Z5601 u26 26) u90 90),Z992,Z992⟩,⟨Z1886,(R Z6992 u92 92),Z1886,Z1886⟩,(R u113 Z2934 113),Z4927⟩⟩,⟨⟨⟨Z165,(R (R (R Z5124 u26 26) u78 78) u90 90),Z165,Z165⟩,⟨Z1156,Z5861,Z1156,Z1156⟩,⟨(R u43 Z2243 43),(R Z7311 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 (R Z3287 u62 62) 64)⟩,⟨⟨Z455,Z5300,Z455,Z455⟩,⟨Z1495,(R Z6458 u88 88),Z1495,Z1495⟩,⟨(R u49 Z2490 49),(R (R Z7502 u88 88) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3677⟩,⟨⟨(R u72 Z808 72),Z5502,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u64 Z1643 64),Z6898,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2712 113),(R Z7656 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4384 u87 87)⟩,⟨⟨Z1008,(R (R (R Z5625 u26 26) u90 90) u102 102),Z1008,Z1008⟩,⟨Z1997,Z7031,Z1997,Z1997⟩,(R u43 Z3018 43),(R Z4973 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5015,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R Z5664 u102 102),Z1093,Z1093⟩,⟨Z2060,Z7149,Z2060,Z2060⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u65 Z225 65),(R Z5186 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1275 u26 26),(R Z6124 u88 88),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 Z2299 45),(R Z7366 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3462⟩,⟨⟨(R u107 Z554 107),(R Z5374 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u126 Z1560 126),Z6718,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u49 Z2530 49),(R Z7571 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3800⟩,⟨⟨(R Z904 u26 26),(R Z5546 u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1782 u102 102),Z6938,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2834 u120 120),(R Z7693 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z4472⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5064 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1109,Z5742,Z1109,Z1109⟩,⟨Z2176,Z7218,Z2176,Z2176⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z323 u8 8),(R (R Z5236 u26 26) u90 90),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1397,(R Z6312 u92 92),Z1397,Z1397⟩,⟨(R u109 Z2327 109),Z7419,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3527⟩,⟨⟨(R u45 Z622 45),(R (R Z5434 u26 26) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1586,Z6798,Z1586,Z1586⟩,⟨(R u49 Z2591 49),Z7601,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3890⟩,⟨⟨Z960,(R Z5580 u87 87),Z960,Z960⟩,⟨Z1866,Z6969,Z1866,Z1866⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7787,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩,(R Z4640 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5109 u78 78) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),Z5787,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u107 Z2230 107),Z7261,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u72 Z394 72),Z5268,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1432,Z6416,Z1432,Z1432⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7454,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3613⟩,⟨⟨(R Z748 u16 16),Z5478,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1617,Z6831,Z1617,Z1617⟩,⟨Z2663,(R (R Z7643 u88 88) u92 92),Z2663,Z2663⟩,Z4236⟩,⟨⟨Z996,(R (R Z5607 u26 26) u90 90),Z996,Z996⟩,⟨Z1890,Z7002,Z1890,Z1890⟩,(R (R Z2968 u26 26) u62 62),Z4936⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5138 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1160,(R Z5982 u88 88),Z1160,Z1160⟩,⟨(R u43 Z2248 43),(R (R Z7322 u16 16) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3351⟩,⟨⟨Z500,(R (R Z5314 u26 26) u90 90),Z500,Z500⟩,⟨Z1506,(R Z6466 u88 88),Z1506,Z1506⟩,⟨(R u113 Z2508 113),(R Z7507 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3688⟩,⟨⟨(R u72 Z812 72),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R (R Z1674 u92 92) u128 128),Z6908,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2719 113),(R Z7662 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4410 u87 87)⟩,⟨⟨Z1025,(R (R (R Z5631 u26 26) u90 90) u102 102),Z1025,Z1025⟩,⟨Z2025,(R Z7065 u16 16),Z2025,Z2025⟩,(R u107 Z3035 107),(R (R Z4979 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5031 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1097,Z5687,Z1097,Z1097⟩,⟨Z2080,(R Z7175 u16 16),Z2080,Z2080⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u65 Z232 65),(R (R Z5209 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1299,(R Z6186 u88 88),Z1299,Z1299⟩,⟨(R u45 Z2310 45),(R Z7399 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3467⟩,⟨⟨Z559,Z5379,Z559,Z559⟩,⟨Z1574,Z6727,Z1574,Z1574⟩,⟨(R u113 Z2550 113),(R Z7575 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3830⟩,⟨⟨Z921,(R Z5556 u87 87),Z921,Z921⟩,⟨(R u107 Z1818 107),(R Z6947 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7736 u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,Z4516⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5078 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,(R Z5753 u102 102),Z1113,Z1113⟩,⟨Z2202,(R Z7230 u88 88),Z2202,Z2202⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨(R u72 Z333 72),(R (R Z5241 u26 26) u90 90),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1403,Z6320,Z1403,Z1403⟩,⟨(R u45 Z2331 45),(R Z7425 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3547⟩,⟨⟨(R u109 Z659 109),(R (R Z5440 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1590,Z6809,Z1590,Z1590⟩,⟨(R u113 Z2612 113),Z7608,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4084⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5590 u26 26) u90 90) u102 102),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1876,(R Z6974 u88 88),Z1876,Z1876⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7809,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩,Z4692⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5115 u26 26) u78 78) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),Z5806,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u107 Z2235 107),Z7273,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u64 Z3271 64)⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z5274,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R Z1439 u26 26),Z6426,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2435,Z7462,Z2435,Z2435⟩,Z3637⟩,⟨⟨Z756,(R Z5485 u102 102),Z756,Z756⟩,⟨(R Z1622 u87 87),Z6850,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2674,(R (R Z7647 u88 88) u92 92),Z2674,Z2674⟩,Z4310⟩,⟨⟨Z1000,(R (R Z5611 u26 26) u90 90),Z1000,Z1000⟩,⟨(R Z1939 u102 102),Z7006,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u126 Z2983 126),(R Z4944 u102 102)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5150 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1166,Z6044,Z1166,Z1166⟩,⟨(R u43 Z2252 43),(R Z7330 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3373⟩,⟨⟨(R Z509 u90 90),(R Z5337 u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1515,(R Z6484 u88 88),Z1515,Z1515⟩,⟨(R u113 Z2513 113),(R Z7525 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3712⟩,⟨⟨Z822,(R (R (R Z5516 u26 26) u87 87) u90 90),Z822,Z822⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6917 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2734,(R Z7667 u88 88),Z2734,Z2734⟩,(R (R Z4428 u26 26) u90 90)⟩,⟨⟨(R Z1038 u88 88),(R (R Z5637 u26 26) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2041,Z7086,Z2041,Z2041⟩,(R u107 Z3044 107),(R (R (R Z4983 u26 26) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4990 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1056,(R (R Z5646 u26 26) u90 90),Z1056,Z1056⟩,⟨Z2049,(R Z7109 u88 88),Z2049,Z2049⟩,(R u64 Z3070 64)⟩,⟨⟨(R u72 Z186 72),(R Z5162 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1202,(R Z6062 u92 92),Z1202,Z1202⟩,⟨(R u107 Z2273 107),(R (R Z7340 u16 16) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3434⟩,⟨⟨(R u43 Z522 43),(R (R Z5346 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1521,(R Z6538 u92 92),Z1521,Z1521⟩,⟨(R u113 Z2518 113),Z7535,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5534 u87 87) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R Z6928 u16 16),Z1754,Z1754⟩,⟨Z2787,(R Z7674 u88 88),Z2787,Z2787⟩,(R (R Z4448 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5044,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,(R Z5709 u102 102),Z1102,Z1102⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7185 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z267,Z5221,Z267,Z267⟩,⟨Z1306,(R Z6280 u16 16),Z1306,Z1306⟩,⟨(R u109 Z2317 109),Z7407,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3495⟩,⟨⟨Z602,Z5416,Z602,Z602⟩,⟨Z1579,(R Z6775 u16 16),Z1579,Z1579⟩,⟨(R u113 Z2555 113),(R Z7589 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3861⟩,⟨⟨(R Z933 u90 90),(R Z5566 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1837,(R Z6961 u92 92),Z1837,Z1837⟩,⟨(R u56 Z2847 56),(R Z7763 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩,Z4556⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5096 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,(R Z5765 u102 102),Z1128,Z1128⟩,⟨(R u43 Z2214 43),Z7240,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u72 Z381 72),(R Z5250 u102 102),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1411 u92 92),(R Z6364 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2356 109),(R Z7431 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3589⟩,⟨⟨(R Z692 u16 16),Z5453,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1602,(R Z6820 u88 88),Z1602,Z1602⟩,⟨Z2628,Z7619,Z2628,Z2628⟩,(R Z4148 u78 78)⟩,⟨⟨Z989,(R (R Z5598 u26 26) u90 90),Z989,Z989⟩,⟨Z1883,(R Z6979 u88 88),Z1883,Z1883⟩,(R u49 Z2898 49),(R (R Z4913 u78 78) u102 102)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5120 u26 26) u78 78) u90 90),Z161,Z161⟩,⟨Z1153,Z5851,Z1153,Z1153⟩,⟨(R u107 Z2240 107),(R Z7303 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R u65 Z437 65),(R Z5291 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,(R Z6450 u88 88),Z1490,Z1490⟩,⟨(R Z2484 u128 128),(R Z7489 u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3671⟩,⟨⟨Z774,Z5496,Z774,Z774⟩,⟨(R u64 Z1632 64),Z6859,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2679 u120 120),(R Z7653 u88 88),(R Z2679 u120 120),(R Z2679 u120 120)⟩,(R (R (R Z4370 u26 26) u87 87) u90 90)⟩,⟨⟨Z1005,(R (R Z5619 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1964,Z7018,Z1964,Z1964⟩,Z2999,Z4963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5012,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1089 u87 87),Z5657,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2054,Z7140,Z2054,Z2054⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u1 Z201 1),(R (R Z5167 u78 78) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u56 Z1214 56),Z6070,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u107 Z2277 107),(R (R Z7358 u16 16) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3455⟩,⟨⟨(R u107 Z547 107),Z5353,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1545 u26 26) u62 62),Z6586,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u49 Z2526 49),(R (R Z7568 u88 88) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5542 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1779 u102 102),Z6935,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2807,(R Z7682 u88 88),Z2807,Z2807⟩,(R (R Z4460 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5059 u78 78) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1106,Z5732,Z1106,Z1106⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7207,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 Z3193 126)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5228 u87 87),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1365,Z6300,Z1365,Z1365⟩,⟨(R u109 Z2324 109),Z7415,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3501⟩,⟨⟨(R Z616 u92 92),(R (R Z5431 u26 26) u90 90),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1583,(R Z6794 u88 88),Z1583,Z1583⟩,⟨Z2575,Z7598,Z2575,Z2575⟩,Z3881⟩,⟨⟨Z957,(R Z5574 u87 87),Z957,Z957⟩,⟨Z1853,Z6966,Z1853,Z1853⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7782,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩,Z4580⟩⟩,⟨⟨⟨Z88,(R (R Z5105 u78 78) u87 87),Z88,Z88⟩,⟨Z1138,Z5776,Z1138,Z1138⟩,⟨(R u107 Z2227 107),(R Z7252 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u72 Z388 72),(R Z5260 u102 102),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1423,Z6406,Z1423,Z1423⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7448 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3595⟩,⟨⟨(R Z697 u16 16),Z5463,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1610,(R Z6824 u88 88),Z1610,Z1610⟩,⟨Z2648,(R Z7635 u88 88),Z2648,Z2648⟩,(R (R Z4204 u26 26) u90 90)⟩,⟨⟨Z993,(R (R Z5602 u26 26) u90 90),Z993,Z993⟩,⟨Z1887,(R Z6993 u92 92),Z1887,Z1887⟩,(R u113 Z2937 113),(R Z4929 u102 102)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z5126 u26 26) u78 78) u90 90),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1157,Z5867,Z1157,Z1157⟩,⟨(R u43 Z2244 43),(R Z7312 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3322⟩,⟨⟨Z459,Z5302,Z459,Z459⟩,⟨Z1500,(R Z6460 u88 88),Z1500,Z1500⟩,⟨(R u49 Z2496 49),(R Z7503 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3680⟩,⟨⟨Z809,(R (R (R Z5509 u26 26) u87 87) u90 90),Z809,Z809⟩,⟨(R Z1646 u16 16),(R Z6901 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2713 113),(R Z7657 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4386 u87 87)⟩,⟨⟨Z1009,(R (R (R Z5626 u26 26) u90 90) u102 102),Z1009,Z1009⟩,⟨Z2017,Z7032,Z2017,Z2017⟩,(R u107 Z3028 107),(R Z4974 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5018,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1094 u87 87),Z5669,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u56 Z2061 56),Z7164,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u65 Z226 65),(R Z5191 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1278 u26 26),Z6140,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 Z2300 45),(R Z7367 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3463⟩,⟨⟨(R u107 Z556 107),Z5375,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1566 u78 78) u90 90),(R Z6719 u88 88),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u49 Z2531 49),(R Z7572 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3823⟩,⟨⟨(R Z905 u26 26),(R Z5548 u87 87),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1784,Z6941,Z1784,Z1784⟩,⟨(R (R Z2835 u87 87) u120 120),Z7700,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,Z4476⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5065 u78 78) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,Z5744,Z1110,Z1110⟩,⟨Z2177,(R Z7227 u88 88),Z2177,Z2177⟩,(R u126 Z3204 126)⟩,⟨⟨(R u72 Z328 72),(R (R Z5237 u26 26) u90 90),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1398,Z6314,Z1398,Z1398⟩,⟨(R u109 Z2328 109),Z7420,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3533⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5435 u26 26) u90 90) u102 102),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1587,Z6801,Z1587,Z1587⟩,⟨(R u113 Z2602 113),Z7602,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4052 u78 78)⟩,⟨⟨Z970,(R Z5585 u87 87),Z970,Z970⟩,⟨Z1869,(R Z6971 u88 88),Z1869,Z1869⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7788,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩,(R Z4648 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5110 u78 78) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),Z5796,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u107 Z2232 107),Z7262,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3263⟩,⟨⟨(R u72 Z397 72),(R Z5269 u102 102),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1433,Z6418,Z1433,Z1433⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7455,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3614⟩,⟨⟨(R Z749 u16 16),Z5480,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1619 u87 87),(R Z6839 u92 92),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2664,(R (R Z7644 u88 88) u92 92),Z2664,Z2664⟩,Z4252⟩,⟨⟨Z997,(R (R Z5608 u26 26) u90 90),Z997,Z997⟩,⟨(R u45 Z1892 45),Z7003,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2972 u26 26) u62 62),(R (R Z4939 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5145 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1161,(R Z5984 u88 88),Z1161,Z1161⟩,⟨(R u43 Z2249 43),(R Z7323 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3352⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (R Z5327 u26 26) u87 87) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1507,(R Z6476 u88 88),Z1507,Z1507⟩,⟨(R u113 Z2509 113),(R Z7508 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3707⟩,⟨⟨Z813,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z813,Z813⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z6909,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2720 113),(R Z7663 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4418 u87 87)⟩,⟨⟨Z1031,(R (R Z5632 u26 26) u90 90),Z1031,Z1031⟩,⟨Z2028,(R Z7070 u88 88),Z2028,Z2028⟩,(R u107 Z3037 107),(R (R Z4980 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5033 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,Z5693,Z1098,Z1098⟩,⟨(R u72 Z2082 72),(R (R Z7176 u16 16) u88 88),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u65 Z233 65),Z5210,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1301 u90 90),(R Z6188 u88 88),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2312 45),(R Z7401 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3488⟩,⟨⟨Z565,Z5381,Z565,Z565⟩,⟨Z1575,Z6739,Z1575,Z1575⟩,⟨(R u113 Z2551 113),(R Z7576 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3845⟩,⟨⟨Z922,(R Z5558 u87 87),Z922,Z922⟩,⟨(R u107 Z1819 107),Z6950,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2839 u87 87),(R Z7737 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5083 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5756,Z1114,Z1114⟩,⟨Z2203,(R Z7231 u88 88),Z2203,Z2203⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R u72 Z335 72),(R (R Z5242 u26 26) u90 90),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1407 u92 92),Z6332,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2333 45),(R Z7426 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3548⟩,⟨⟨(R u109 Z660 109),(R (R Z5442 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1591,Z6811,Z1591,Z1591⟩,⟨(R u113 Z2614 113),Z7609,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4120⟩,⟨⟨(R Z984 u87 87),(R (R Z5592 u26 26) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1877,(R Z6975 u88 88),Z1877,Z1877⟩,⟨(R u56 Z2859 56),Z7813,(R u56 Z2859 56),(R u56 Z2859 56)⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5116 u26 26) u78 78) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1149,Z5815,Z1149,Z1149⟩,⟨(R u107 Z2236 107),(R Z7294 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z5282,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1466,Z6430,Z1466,Z1466⟩,⟨(R Z2457 u16 16),Z7463,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3639⟩,⟨⟨Z758,(R Z5487 u102 102),Z758,Z758⟩,⟨(R Z1623 u87 87),Z6851,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2675 u120 120),(R (R Z7648 u88 88) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(R (R Z4318 u26 26) u90 90)⟩,⟨⟨Z1001,(R (R Z5612 u26 26) u90 90),Z1001,Z1001⟩,⟨Z1950,Z7007,Z1950,Z1950⟩,(R u126 Z2984 126),Z4949⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5151 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1167,Z6050,Z1167,Z1167⟩,⟨(R u107 Z2269 107),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3378⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5339 u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1516,(R Z6486 u88 88),Z1516,Z1516⟩,⟨(R u113 Z2514 113),(R Z7526 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3716⟩,⟨⟨(R u72 Z823 72),(R (R (R Z5518 u26 26) u87 87) u90 90),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6919 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2750 56),(R Z7668 u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R (R Z4430 u26 26) u90 90)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5638 u26 26) u90 90),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2043,Z7091,Z2043,Z2043⟩,Z3047,(R (R Z4984 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4996,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1057,(R (R Z5651 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2050,(R Z7114 u88 88),Z2050,Z2050⟩,Z3080⟩,⟨⟨Z191,(R Z5164 u78 78),Z191,Z191⟩,⟨(R u56 Z1205 56),(R Z6064 u92 92),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u107 Z2274 107),(R Z7344 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3451⟩,⟨⟨(R u43 Z531 43),(R (R Z5347 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1522,(R Z6540 u92 92),Z1522,Z1522⟩,⟨(R u113 Z2519 113),Z7537,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5536 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z6932,Z1755,Z1755⟩,⟨(R u56 Z2795 56),(R Z7678 u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(R (R Z4450 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,Z5046,Z35,Z35⟩,⟨Z1103,Z5714,Z1103,Z1103⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7190 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5222 u26 26) u87 87) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1360,(R Z6281 u16 16),Z1360,Z1360⟩,⟨(R u109 Z2319 109),(R Z7411 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3496⟩,⟨⟨(R Z612 u92 92),(R (R (R Z5418 u26 26) u87 87) u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1580,(R Z6781 u88 88),Z1580,Z1580⟩,⟨(R u113 Z2556 113),(R Z7592 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3866⟩,⟨⟨(R Z934 u90 90),(R Z5567 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1838,Z6962,Z1838,Z1838⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7776,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩,(R Z4560 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5102 u26 26) u78 78) u87 87) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z5768,Z1129,Z1129⟩,⟨(R u43 Z2223 43),(R Z7248 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3237⟩,⟨⟨(R u72 Z383 72),Z5252,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1419,Z6372,Z1419,Z1419⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7436,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3591⟩,⟨⟨(R Z693 u16 16),Z5455,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1604,(R Z6821 u88 88),Z1604,Z1604⟩,⟨(R u56 Z2645 56),Z7624,(R u56 Z2645 56),(R u56 Z2645 56)⟩,(R Z4152 u78 78)⟩,⟨⟨Z990,(R (R Z5599 u26 26) u90 90),Z990,Z990⟩,⟨Z1884,(R Z6980 u88 88),Z1884,Z1884⟩,(R u49 Z2902 49),(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z5121 u26 26) u78 78) u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1154,Z5854,Z1154,Z1154⟩,⟨(R u107 Z2241 107),(R Z7305 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u65 Z440 65),Z5297,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,(R (R Z6454 u88 88) u92 92),Z1493,Z1493⟩,⟨(R Z2485 u128 128),Z7492,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3672⟩,⟨⟨Z775,Z5498,Z775,Z775⟩,⟨Z1636,Z6887,Z1636,Z1636⟩,⟨(R Z2680 u120 120),(R Z7654 u88 88),(R Z2680 u120 120),(R Z2680 u120 120)⟩,(R (R (R Z4372 u26 26) u87 87) u90 90)⟩,⟨⟨Z1006,(R (R Z5620 u26 26) u90 90),Z1006,Z1006⟩,⟨Z1967,Z7023,Z1967,Z1967⟩,(R u43 Z3005 43),Z4965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5013 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1090 u87 87),Z5658,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u56 Z2055 56),Z7141,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u1 Z206 1),(R (R Z5169 u78 78) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 Z1219 56),Z6072,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u107 Z2278 107),(R Z7364 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3456⟩,⟨⟨(R u107 Z548 107),Z5360,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u126 Z1549 126),Z6588,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u49 Z2528 49),(R Z7569 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5543 u87 87) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1780 u102 102),(R Z6936 u92 92),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2827,(R Z7683 u88 88),Z2827,Z2827⟩,(R (R Z4466 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5060 u26 26) u78 78) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z5738,Z1107,Z1107⟩,⟨Z2155,(R Z7215 u88 88),Z2155,Z2155⟩,(R u126 Z3201 126)⟩,⟨⟨Z300,(R Z5229 u87 87),Z300,Z300⟩,⟨Z1371,(R Z6302 u88 88),Z1371,Z1371⟩,⟨(R u109 Z2325 109),Z7417,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3505⟩,⟨⟨(R Z617 u92 92),(R (R Z5432 u26 26) u90 90),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1584,(R Z6796 u92 92),Z1584,Z1584⟩,⟨(R u49 Z2579 49),Z7599,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3882⟩,⟨⟨Z958,(R Z5576 u87 87),Z958,Z958⟩,⟨Z1856,Z6967,Z1856,Z1856⟩,⟨(R u56 Z2852 56),Z7783,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z4588⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5106 u78 78) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,Z5780,Z1139,Z1139⟩,⟨(R u107 Z2228 107),Z7259,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u72 Z390 72),Z5262,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1430,(R Z6410 u92 92),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7449 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3601⟩,⟨⟨(R Z746 u16 16),Z5475,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1611,(R Z6825 u88 88),Z1611,Z1611⟩,⟨Z2652,(R Z7636 u88 88),Z2652,Z2652⟩,(R Z4224 u102 102)⟩,⟨⟨Z994,(R (R Z5603 u26 26) u90 90),Z994,Z994⟩,⟨Z1888,(R Z6997 u92 92),Z1888,Z1888⟩,Z2942,Z4931⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5133 u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1158,Z5972,Z1158,Z1158⟩,⟨(R u43 Z2245 43),(R Z7317 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3325⟩,⟨⟨Z472,Z5304,Z472,Z472⟩,⟨Z1503,(R Z6462 u88 88),Z1503,Z1503⟩,⟨(R u113 Z2506 113),(R Z7504 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3682⟩,⟨⟨Z810,(R (R (R Z5510 u26 26) u87 87) u90 90),Z810,Z810⟩,⟨Z1654,Z6904,Z1654,Z1654⟩,⟨(R u113 Z2714 113),(R Z7658 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4390 u87 87) u102 102)⟩,⟨⟨Z1018,(R (R (R Z5627 u26 26) u90 90) u102 102),Z1018,Z1018⟩,⟨Z2020,(R Z7054 u16 16),Z2020,Z2020⟩,(R u107 Z3031 107),(R Z4976 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5023,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5675,Z1095,Z1095⟩,⟨(R u56 Z2063 56),Z7167,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z227 65),(R (R Z5195 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,Z6160,Z1293,Z1293⟩,⟨(R u45 Z2301 45),(R Z7388 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3464⟩,⟨⟨(R u107 Z557 107),Z5376,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1572,Z6722,Z1572,Z1572⟩,⟨(R u49 Z2532 49),(R Z7573 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3826⟩,⟨⟨Z906,(R Z5550 u87 87),Z906,Z906⟩,⟨(R u43 Z1789 43),Z6942,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2836 u87 87) u120 120),Z7708,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,Z4510⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5067 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,Z5746,Z1111,Z1111⟩,⟨Z2178,(R (R Z7228 u88 88) u92 92),Z2178,Z2178⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R u72 Z330 72),(R (R Z5238 u26 26) u90 90),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1399,Z6316,Z1399,Z1399⟩,⟨Z2329,(R Z7423 u88 88),Z2329,Z2329⟩,Z3540⟩,⟨⟨(R u45 Z634 45),(R (R Z5437 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1588,(R Z6806 u88 88),Z1588,Z1588⟩,⟨(R u113 Z2603 113),Z7603,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4072 u26 26) u90 90)⟩,⟨⟨Z971,(R (R Z5587 u26 26) u90 90),Z971,Z971⟩,⟨Z1873,(R (R Z6972 u88 88) u92 92),Z1873,Z1873⟩,⟨(R u56 Z2856 56),Z7791,(R u56 Z2856 56),(R u56 Z2856 56)⟩,Z4674⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5112 u78 78) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),Z5802,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u107 Z2233 107),Z7267,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z5270,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R Z1434 u26 26),Z6420,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7456,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3616⟩,⟨⟨Z750,(R Z5482 u102 102),Z750,Z750⟩,⟨(R Z1620 u87 87),(R Z6843 u92 92),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2669,(R (R Z7645 u88 88) u92 92),Z2669,Z2669⟩,(R Z4258 u87 87)⟩,⟨⟨Z998,(R (R (R Z5609 u26 26) u90 90) u102 102),Z998,Z998⟩,⟨(R u109 Z1930 109),Z7004,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u126 Z2973 126),Z4940⟩⟩,⟨⟨⟨Z176,(R Z5147 u78 78),Z176,Z176⟩,⟨Z1162,(R Z5992 u92 92),Z1162,Z1162⟩,⟨(R u43 Z2250 43),(R Z7327 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3353⟩,⟨⟨(R Z507 u78 78),(R Z5330 u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1513,(R Z6478 u88 88),Z1513,Z1513⟩,⟨(R u113 Z2511 113),(R Z7509 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3708⟩,⟨⟨(R u72 Z820 72),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z6910,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2725 113),(R Z7664 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R (R Z4424 u26 26) u90 90)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5633 u26 26) u90 90),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2032,Z7073,Z2032,Z2032⟩,(R u107 Z3041 107),(R (R Z4981 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5036,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1099,Z5695,Z1099,Z1099⟩,⟨(R u72 Z2084 72),(R (R Z7178 u16 16) u92 92),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u65 Z237 65),Z5213,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1302 u90 90),(R Z6236 u16 16),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 Z2314 109),Z7402,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3489⟩,⟨⟨Z579,Z5400,Z579,Z579⟩,⟨Z1576,(R Z6752 u88 88),Z1576,Z1576⟩,⟨(R u113 Z2552 113),Z7580,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3847⟩,⟨⟨(R Z930 u90 90),(R (R Z5561 u87 87) u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1827 107),Z6955,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2841 56),(R Z7741 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5085 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1115,Z5758,Z1115,Z1115⟩,⟨Z2204,(R Z7233 u88 88),Z2204,Z2204⟩,(R u126 Z3209 126)⟩,⟨⟨Z341,(R (R Z5244 u26 26) u90 90),Z341,Z341⟩,⟨(R Z1408 u92 92),Z6350,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2334 45),(R Z7428 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3553⟩,⟨⟨(R u109 Z664 109),Z5445,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1592,Z6812,Z1592,Z1592⟩,⟨(R u113 Z2616 113),Z7612,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4124 u78 78)⟩,⟨⟨(R Z985 u87 87),(R (R Z5593 u26 26) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1879,(R Z6976 u88 88),Z1879,Z1879⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7834,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩,Z4728⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5117 u26 26) u78 78) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1150,Z5838,Z1150,Z1150⟩,⟨(R u107 Z2237 107),(R (R Z7295 u16 16) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z5284,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1471,Z6434,Z1471,Z1471⟩,⟨Z2479,Z7464,Z2479,Z2479⟩,Z3641⟩,⟨⟨Z762,Z5488,Z762,Z762⟩,⟨(R Z1624 u87 87),Z6852,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2676 u120 120),(R (R Z7649 u88 88) u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,(R (R Z4320 u26 26) u90 90)⟩,⟨⟨Z1002,(R (R Z5614 u26 26) u90 90),Z1002,Z1002⟩,⟨Z1955,Z7011,Z1955,Z1955⟩,Z2986,(R (R Z4953 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5152 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1168,Z6052,Z1168,Z1168⟩,⟨(R u107 Z2270 107),(R (R Z7334 u16 16) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3388⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5341 u26 26) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1517,(R Z6488 u88 88),Z1517,Z1517⟩,⟨(R u113 Z2515 113),Z7532,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3719⟩,⟨⟨(R Z826 u78 78),(R (R (R Z5520 u26 26) u87 87) u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6920 u16 16) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u126 Z2769 126),(R Z7669 u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R (R Z4432 u26 26) u90 90)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5640 u26 26) u90 90),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2044,(R Z7097 u92 92),Z2044,Z2044⟩,Z3052,(R (R Z4985 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20726 ok20726)
