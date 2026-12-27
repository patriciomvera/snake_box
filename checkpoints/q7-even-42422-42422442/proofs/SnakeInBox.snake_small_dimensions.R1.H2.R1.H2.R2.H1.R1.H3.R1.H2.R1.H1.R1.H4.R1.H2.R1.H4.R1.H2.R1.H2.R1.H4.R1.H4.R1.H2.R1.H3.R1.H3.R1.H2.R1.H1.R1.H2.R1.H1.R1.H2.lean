import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s25531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1116976278525018136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94905178124558541550665754) (lf 9150539929242110165056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056347) (lf 855775192826708006) (lf 2056347) (lf 2056347))) (node (node (lf 92919001325701) (lf 3342691) (lf 92919001325701) (lf 92919001325701)) (node (lf 90068884478223274941366282) (lf 7084369466302363254814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 69823216705583) (lf 103359663538232) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638257863) (lf 1062953972912341048) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 819747502097350696) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 100060658843692) (lf 1450033) (lf 1450033)) (node (lf 15503843527) (lf 7010501415318493364236) (lf 15503843527) (lf 15503843527)) (lf 66528306159701)) (node (node (lf 10671562903) (lf 684626313297985552) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 105565196386356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448521) (lf 846758097833099284) (lf 14027448521) (lf 14027448521)) (lf 16980549821))) (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 9150422813661565763608) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9224227824150620029098) (lf 139651399532616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1802448) (lf 8560081977201117233194) (lf 1802448) (lf 1802448))) (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898317) (lf 9298059819944828796958) (lf 33538124898317) (lf 33538124898317)) (node (lf 105015911309487) (lf 6493992579054663139336) (lf 105015911309487) (lf 105015911309487)) (node (lf 136904835899561) (lf 9002893917958615629886) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436219409) (lf 954858789453594670) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783057) (lf 16643981356) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912455614601) (lf 8707655913298387664908) (lf 114912455614601) (lf 114912455614601)) (lf 9298276040563618513108)) (node (node (lf 10268885140) (lf 92368640737296) (lf 10268885140) (lf 10268885140)) (node (lf 1098977826827436180) (lf 9298276004821570879540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632852) (lf 6936723459416915230756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089209))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 139648178307096) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362575925) (lf 138552693194836) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 846773490995888176) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060971) (lf 6641611585233067819048) (lf 61026184060971) (lf 61026184060971)) (node (lf 4362592317) (lf 8560054936911655288840) (lf 4362592317) (lf 4362592317)) (lf 16846282987)) (node (node (lf 3422724115) (lf 864793393975787578) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 102266258800686) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 59928820162629) (lf 6125057700878335901710) (lf 59928820162629) (lf 59928820162629)) (lf 9372063017957968363702)) (node (node (lf 499725) (lf 105562780467216) (lf 499725) (lf 499725)) (node (lf 1107989974220161190) (lf 113261912113206) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974871) (lf 6936777502612443775012) (lf 974871) (lf 974871)) (lf 3326217))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 927828389891768350) (lf 97318121824421) (lf 97318121824421)) (node (lf 138551150198964) (lf 950352991003951142) (lf 138551150198964) (lf 138551150198964)) (node (lf 16443580645) (lf 9003074054247129382960) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387275) (lf 1135014318145765392) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155279) (lf 9150485872852442087464) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663171) (lf 8707709954294892953608) (lf 1663171) (lf 1663171)) (lf 69826438324303)) (node (node (lf 99516071190661) (lf 1135023667417153620) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538661834789) (lf 9372062977818008420398) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858300559) (lf 6936714443421567451156) (lf 114912858300559) (lf 114912858300559)) (lf 16980598971)) (node (node (lf 532511) (lf 6715326495137909162008) (lf 532511) (lf 532511)) (node (lf 35737953542169) (lf 116560715481146) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 8560145024297365651492) (lf 1007709) (lf 1007709)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 9297942723055982067736) (lf 125906229436549) (lf 125906229436549)) (node (lf 105016045559987) (lf 138551351017536) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389369941) (lf 1071947978161717286) (lf 8389369941) (lf 8389369941))) (node (node (lf 110511187435657) (lf 3342697) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167022219) (lf 9371765731446508404766) (lf 129205167022219) (lf 129205167022219)) (node (lf 69823216672799) (lf 630578718380752904) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577781927) (lf 8560145037491505184828) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854089) (lf 98966985670700) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622097) (lf 954865381221548076) (lf 35737416622097) (lf 35737416622097)) (node (lf 57729796874311) (lf 747674507715854348) (lf 57729796874311) (lf 57729796874311)) (lf 68727597867061)) (node (node (lf 10671546503) (lf 9371630615761105649680) (lf 10671546503) (lf 10671546503)) (node (lf 103915996995733) (lf 109963242962996) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912791167120) (lf 1098959680723943444) (lf 114912791167120) (lf 114912791167120)) (lf 139104664527037))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 7822284261949826400280) (lf 100617059360903) (lf 100617059360903)) (node (lf 9224227823600260169882) (lf 1144030862041055308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 846770192461004842) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 113260301500446) (lf 26941055082509) (lf 26941055082509)) (node (lf 140200551866527) (lf 8560027915313891016712) (lf 140200551866527) (lf 140200551866527)) (lf 1049465172316979368)) (node (node (lf 114908697059469) (lf 1144009973803499566) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318457376912) (lf 6715425586424339398702) (lf 97318457376912) (lf 97318457376912)) (node (lf 1044949476249747652) (lf 1062926485121597452) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9298262528114529304756)) (node (node (lf 1269787) (lf 1143993478645383184) (lf 1269787) (lf 1269787)) (node (lf 31339772796967) (lf 102266795671606) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 6494019616045590200356) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2072769))) (node (node (node (lf 7231862348606289805445) (lf 3440973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 6420223629252828135454) (lf 57728185999399) (lf 57728185999399)) (node (lf 4094074925) (lf 139654889193596) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1062946276330897456) (lf 1876069) (lf 1876069))) (node (node (lf 79174300680324) (lf 878285499884830736) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026184060943) (lf 95668786282536) (lf 61026184060943) (lf 61026184060943)) (node (lf 4362575929) (lf 7010555456314998652936) (lf 4362575929) (lf 4362575929)) (lf 15772246187)) (node (node (lf 12013707411) (lf 1135014320964337722) (lf 12013707411) (lf 12013707411)) (node (lf 133603213615283) (lf 105564793733166) (lf 133603213615283) (lf 133603213615283)) (node (lf 100344237589254090412032012) (lf 8560036925811680657422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13872496543863466164280)) (node (node (lf 2080563215) (lf 9664299024) (lf 2080563215) (lf 2080563215)) (node (lf 9076653868811560468630) (lf 139650191573046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 855774093315080228) (lf 1728663) (lf 1728663)) (lf 3473689))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 1144001175226777630) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356244527) (lf 116009885696042) (lf 35738356244527) (lf 35738356244527)) (node (lf 15906676933) (lf 7010609522600271380530) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 878307490654584856) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218744414351) (lf 9150539916047970631720) (lf 96218744414351) (lf 96218744414351)) (node (lf 97926681079912863791333380) (lf 8560172030501967134728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1144045712696983758)) (node (node (lf 810731505810817156) (lf 16913031292) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412517) (lf 100067638165556) (lf 64324987412517) (lf 64324987412517)) (node (lf 113813078204559) (lf 747678905762365460) (lf 113813078204559) (lf 113813078204559)) (lf 9372081034555501134010)) (node (node (lf 303139) (lf 7379454317788934766616) (lf 303139) (lf 303139)) (node (lf 66524279119897) (lf 138550948364346) (lf 66524279119897) (lf 66524279119897)) (node (lf 614427) (lf 6936741474914936373286) (lf 614427) (lf 614427)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 98966247473176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 138001394393259) (lf 13422395464) (lf 138001394393259) (lf 138001394393259)) (node (lf 1024093) (lf 8707709970787567370278) (lf 1024093) (lf 1024093))) (node (node (lf 7379382255801213173892) (lf 3359091) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578863022218) (lf 9150422816960100646942) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 106115691405471) (lf 6124985639985762959368) (lf 106115691405471) (lf 106115691405471)) (node (lf 66527500754985) (lf 8707746011679214305340) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1140957193) (lf 1597484) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 1144016568389681196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 57729259970569) (lf 6936741460621285212172) (lf 57729259970569) (lf 57729259970569)) (lf 68727329169461)) (node (node (lf 1253401) (lf 6862900443329807499280) (lf 1253401) (lf 1253401)) (node (lf 134702322573461) (lf 113261777895476) (lf 134702322573461) (lf 134702322573461)) (node (lf 1745107) (lf 8707709960891962720276) (lf 1745107) (lf 1745107)) (lf 14093884496544902398014))) (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 109961363914776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362575931) (lf 1135043453861691468) (lf 4362575931) (lf 4362575931)) (node (lf 1876163) (lf 8560136020396645777450) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 9298113863140357341214) (lf 59926672416781) (lf 59926672416781)) (node (lf 140200551768223) (lf 747672308692598792) (lf 140200551768223) (lf 140200551768223)) (lf 7315742763)) (node (node (lf 97316510998665) (lf 12080930868) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 9371756733043346669614) (lf 1466419) (lf 1466419)) (node (lf 1044949476249731208) (lf 8560136003903971360780) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8121147447)) (node (node (lf 10671579283) (lf 9150395787665754980368) (lf 10671579283) (lf 10671579283)) (node (lf 93696104703966975552176150) (lf 864791189114060854) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729171) (lf 8560054952304818077732) (lf 729171) (lf 729171)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 3408207) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128485) (lf 7084306415907579953182) (lf 57727649128485) (lf 57727649128485)) (node (lf 95509714830349899919687724) (lf 950356287794053132) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7047258149) (lf 7231970450385677025328) (lf 7047258149) (lf 7047258149))) (node (node (lf 9463480452) (lf 878307490117713936) (lf 9463480452) (lf 9463480452)) (node (lf 91277957943850287122137102) (lf 9150395800859894513704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 106115691421873) (lf 9002803816279254106120) (lf 106115691421873) (lf 106115691421873)) (lf 13429720636300764741676)) (node (node (lf 3556974613) (lf 13087801408) (lf 3556974613) (lf 3556974613)) (node (lf 8929043885775664726162) (lf 1144009971320061998) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806795) (lf 8560136005003482988558) (lf 61028331806795) (lf 61028331806795)) (lf 16712114409)) (node (node (lf 105014032031887) (lf 9150539902853831098384) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524279136309) (lf 105565599039546) (lf 66524279136309) (lf 66524279136309)) (node (lf 135254024700054) (lf 1071946878650089508) (lf 135254024700054) (lf 135254024700054)) (lf 3440925))) (node (node (node (lf 79791760605869320014209030) (lf 3391835) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 6862999530218191224862) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738356211743) (lf 950373881993625642) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 8707718984583891894322) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 864780749256523806) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458746023) (lf 9298275998224501112872) (lf 131404458746023) (lf 131404458746023)) (node (lf 954873085387358340) (lf 6493920523659648335884) (lf 954873085387358340) (lf 954873085387358340)) (lf 1144045712428351662)) (node (node (lf 954862087049461892) (lf 1144052856904466556) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325524332597) (lf 7084387492795500675124) (lf 64325524332597) (lf 64325524332597)) (node (lf 936862535504150670) (lf 6936741465019331723284) (lf 936862535504150670) (lf 936862535504150670)) (lf 14020088513050675347516)) (node (node (lf 1351843) (lf 783709901133545496) (lf 1351843) (lf 1351843)) (node (lf 94298575369917379513745432) (lf 9372080998813587701818) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1810635) (lf 6936768496512700645414) (lf 1810635) (lf 1810635)) (lf 3326247)))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 30239321546759) (lf 100065759117336) (lf 30239321546759) (lf 30239321546759)) (node (lf 138001528610987) (lf 9298086864632337252424) (lf 138001528610987) (lf 138001528610987)) (node (lf 778319) (lf 8707908129171172032550) (lf 778319) (lf 778319))) (node (node (lf 7379454317793767399556) (lf 3252619) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416811) (lf 9150449838557864919070) (lf 59926672416811) (lf 59926672416811)) (node (lf 140200686117047) (lf 6936642379230459625480) (lf 140200686117047) (lf 140200686117047)) (node (lf 108807751456828358694338600) (lf 8781695117560772362300) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44533509398541) (lf 878304193596047406) (lf 44533509398541) (lf 44533509398541)) (node (lf 11215908654132681310224) (lf 136347495530540) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 99135754527523827993837576) (lf 8781415867995595816972) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 134706483601589)) (node (node (lf 3825410057) (lf 9297870661063897497616) (lf 3825410057) (lf 3825410057)) (node (lf 134702322458773) (lf 9298113875234985246772) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 9003083046053221351444) (lf 1744981) (lf 1744981)) (lf 17114783983))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (node (lf 68723570860085) (lf 139651802185806) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 8707718980185845383210) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 9298275992726942973982) (lf 59927477723149) (lf 59927477723149)) (node (lf 9371810785588483047582) (lf 8560036922513145774088) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040960235)) (node (node (lf 792713258540826760) (lf 1135014320561684532) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 32439284424723) (lf 9150404811357684154414) (lf 32439284424723) (lf 32439284424723)) (node (lf 1053955576127045770) (lf 8707908114877520871436) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712130743)) (node (node (lf 12550627467) (lf 9150404794865009737744) (lf 12550627467) (lf 12550627467)) (node (lf 100617327796375) (lf 9150449851752004452406) (lf 100617327796375) (lf 100617327796375)) (node (lf 729111) (lf 7010555471708161441828) (lf 729111) (lf 729111)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 9371702681051725103134) (lf 31339370061833) (lf 31339370061833)) (node (lf 139101174472885) (lf 950352989795991572) (lf 139101174472885) (lf 139101174472885)) (node (lf 7852564549) (lf 8781496952580097933360) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789794827) (lf 13087408144) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403519221931) (lf 7600923341861002149928) (lf 131403519221931) (lf 131403519221931)) (node (lf 106115624304816) (lf 855758700152291336) (lf 106115624304816) (lf 106115624304816)) (lf 16913375466)) (node (node (lf 5704687637) (lf 1597516) (lf 5704687637) (lf 5704687637)) (node (lf 33538930286643) (lf 136351119769646) (lf 33538930286643) (lf 33538930286643)) (node (lf 100948774286038799349235726) (lf 6272631656766815633428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8389615731)) (node (node (lf 104464276177038) (lf 9298275985030361579536) (lf 104464276177038) (lf 104464276177038)) (node (lf 31339772715033) (lf 954865381221695546) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901705) (lf 8560136017098110894116) (lf 8120901705) (lf 8120901705)) (lf 3440927))) (node (node (node (lf 92919001325703) (lf 3162467) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560081976655523119240) (lf 9150395795362336374814) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 34638576148527) (lf 1098994318964588586) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047274535) (lf 1062952873400696888) (lf 7047274535) (lf 7047274535))) (node (node (lf 6420178585566483398790) (lf 10603749406) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 954862082686615596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1630279) (lf 6272631652368769122316) (lf 1630279) (lf 1630279)) (lf 16846332147)) (node (node (lf 3691175955) (lf 6420151563962208682000) (lf 3691175955) (lf 3691175955)) (node (lf 33538661720085) (lf 9371783757939645825076) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 8707655917696434176020) (lf 1712209) (lf 1712209)) (lf 14020088509751603462204)) (node (node (lf 1351717) (lf 900803493190008856) (lf 1351717) (lf 1351717)) (node (lf 34638710399027) (lf 1116998268757835840) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056403) (lf 8707655927592038826022) (lf 2056403) (lf 2056403)) (lf 3326251))))) (node (node (node (node (node (lf 90119) (lf 3162419) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 1143997876691894296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 94905178124558541550600218) (lf 9298113881832055013440) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020867216195738) (lf 882796790993584166) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 110511187370117) (lf 3178857) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884532267569981440010) (lf 100066161770526) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 69823216705567) (lf 1062952873400885308) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638257831) (lf 1044942872669356088) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 11275624488) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365801) (lf 12214255660) (lf 26941189365801) (lf 26941189365801)) (node (lf 8486430125394151096454) (lf 8560027917512914272268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528306159669)) (node (node (lf 10268893319) (lf 83572547584016) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337364) (lf 9150449850652492824628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858284177) (lf 855765297222058004) (lf 114912858284177) (lf 114912858284177)) (lf 16980484317))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 9297996766251510611992) (lf 100617059377319) (lf 100617059377319)) (node (lf 9224227824150620029082) (lf 9298276015816687157320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 8707655929791062081578) (lf 843877) (lf 843877))) (node (node (lf 5033517067) (lf 3473785) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 954849988058906654) (lf 59927477723179) (lf 59927477723179)) (node (lf 105015911309471) (lf 738665109437841416) (lf 105015911309471) (lf 105015911309471)) (lf 136904835670185)) (node (node (lf 82209907429028706310520840) (lf 11678277678) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 106114751733905) (lf 16912449580) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912455598217) (lf 8781442889593360089100) (lf 114912455598217) (lf 114912455598217)) (lf 9298276040563618513076)) (node (node (lf 84122707067016) (lf 810727101253910544) (lf 84122707067016) (lf 84122707067016)) (node (lf 1098981675319459988) (lf 9372062981116543303732) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762974726246480931749908) (lf 7010510435711887654948) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2089153))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 9298275989428408090648) (lf 26940786663433) (lf 26940786663433)) (node (lf 68723839311925) (lf 139652204838996) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 855780690384846896) (lf 1990851) (lf 1990851))) (node (node (lf 3020005381) (lf 3506559) (lf 3020005381) (lf 3020005381)) (node (lf 26941189316623) (lf 6715398561528040243240) (lf 26941189316623) (lf 26941189316623)) (node (lf 4362592313) (lf 6567833598545164107784) (lf 4362592313) (lf 4362592313)) (lf 16040943819)) (node (node (lf 82814444134824463330082835) (lf 878307492936286266) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816619602099) (lf 9150422825756193669166) (lf 102816619602099) (lf 102816619602099)) (node (lf 59928820162573) (lf 738668407972724750) (lf 59928820162573) (lf 59928820162573)) (lf 2039929)) (node (node (lf 4093812749) (lf 9150449830861283524624) (lf 4093812749) (lf 4093812749)) (node (lf 1107989974220161174) (lf 116560447045686) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038938879508502) (lf 8707664933691781955620) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3490065))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 10603560990) (lf 92919941079177) (lf 92919941079177)) (node (lf 138551351550132) (lf 950356289538883622) (lf 138551351550132) (lf 138551351550132)) (node (lf 15638241477) (lf 846774590507515954) (lf 15638241477) (lf 15638241477))) (node (node (lf 113809185431691) (lf 878300893584719896) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458762415) (lf 11274911784) (lf 131404458762415) (lf 131404458762415)) (node (lf 1613893) (lf 8781496930589865377800) (lf 1613893) (lf 1613893)) (lf 69826438291535)) (node (node (lf 117108257235077) (lf 16644333688) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538661834773) (lf 9372080992216517935150) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405666967751) (lf 8707601874500905631764) (lf 131405666967751) (lf 131405666967751)) (lf 17114816699)) (node (node (lf 204817) (lf 7084261376612771282968) (lf 204817) (lf 204817)) (node (lf 66524816023605) (lf 9150539925943575281722) (lf 66524816023605) (lf 66524816023605)) (node (lf 761883) (lf 8707718976887310499876) (lf 761883) (lf 761883)) (lf 3227941)))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 1138821) (lf 1138821)) (node (lf 810740302977712260) (lf 9371729699350954491928) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 105016045559979) (lf 139650862661696) (lf 105016045559979) (lf 105016045559979)) (node (lf 761941) (lf 1098969576328593446) (lf 761941) (lf 761941))) (node (node (lf 110512261177481) (lf 3195245) (lf 110512261177481) (lf 110512261177481)) (node (lf 837765199679471754) (lf 7084387480700872769566) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 69823216607263) (lf 8559919828922833928200) (lf 69823216607263) (lf 69823216607263)) (node (lf 15503777959) (lf 8707718990081450033212) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 100066497314860) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605737) (lf 12482723884) (lf 35737416605737) (lf 35737416605737)) (node (lf 57729259986953) (lf 8560036924712169029644) (lf 57729259986953) (lf 57729259986953)) (lf 66528306045013)) (node (node (lf 12282224791) (lf 711647908914774032) (lf 12282224791) (lf 12282224791)) (node (lf 134702859460787) (lf 9150485879449511854132) (lf 134702859460787) (lf 134702859460787)) (node (lf 696403) (lf 7010609506107596963860) (lf 696403) (lf 696403)) (lf 9335178535360133824700))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 105563317338136) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548349) (lf 16643981388) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1044928579018096682) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 9298086841542593069086) (lf 59926672416805) (lf 59926672416805)) (node (lf 105015642808479) (lf 8707601867903835865096) (lf 105015642808479) (lf 105015642808479)) (lf 1117020816129196200)) (node (node (lf 97316511015049) (lf 1144021519413788718) (lf 97316511015049) (lf 97316511015049)) (node (lf 105564995960976) (lf 6862999539014284247086) (lf 105564995960976) (lf 105564995960976)) (node (lf 936859236700815496) (lf 1071933684510556172) (lf 936859236700815496) (lf 936859236700815496)) (lf 9298276040562678857908)) (node (node (lf 253979) (lf 95667175669776) (lf 253979) (lf 253979)) (node (lf 34638441930791) (lf 9150422830154240180278) (lf 34638441930791) (lf 34638441930791)) (node (lf 990909030104334484) (lf 765702100364902436) (lf 990909030104334484) (lf 990909030104334484)) (lf 2040001))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 6641584558137745408030) (lf 57727112241161) (lf 57727112241161)) (node (lf 68723570810925) (lf 9372081032898448162936) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315726437) (lf 1071953475719856176) (lf 7315726437) (lf 7315726437))) (node (node (lf 79174300680324) (lf 819744752043212816) (lf 79174300680324) (lf 79174300680324)) (node (lf 25841409253391) (lf 9371729708147047514152) (lf 25841409253391) (lf 25841409253391)) (node (lf 4362575921) (lf 7231916385199915925512) (lf 4362575921) (lf 4362575921)) (lf 68726792478797)) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 109962840309806) (lf 102816619585683) (lf 102816619585683)) (node (lf 100344827939109294114947084) (lf 6936741461720796839950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13872496543863466033208)) (node (node (lf 4228112407) (lf 1143993478645645328) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558581) (lf 9298276005921082507318) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023623) (lf 936838887815708708) (lf 2023623) (lf 2023623)) (lf 3490073))) (node (node (node (lf 79791760533807327459983364) (lf 3473751) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 95668115193886) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356244511) (lf 950362886877184042) (lf 35738356244511) (lf 35738356244511)) (node (lf 15906676901) (lf 8560136024794692288562) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 10939990040) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384971431) (lf 136350717116456) (lf 131403384971431) (lf 131403384971431)) (node (lf 97926681115941660810297348) (lf 8707908112678497615880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1144045712696983726)) (node (node (lf 954846693886673028) (lf 17046986878) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987412501) (lf 9150404814656219037748) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405532717199) (lf 6936723450620822208532) (lf 131405532717199) (lf 131405532717199)) (lf 2072701)) (node (node (lf 319523) (lf 756688305382555672) (lf 319523) (lf 319523)) (node (lf 66524816023593) (lf 139650460008506) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 8560054953404329705510) (lf 1007643) (lf 1007643)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 9150395792063801491480) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 105015911276715) (lf 1117002666804346952) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810645) (lf 8781496947082539794470) (lf 1810645) (lf 1810645))) (node (node (lf 7379454313395251101828) (lf 3178869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131685) (lf 9371783745845017919518) (lf 26941055131685) (lf 26941055131685)) (node (lf 140200686117051) (lf 6272559592575707807752) (lf 140200686117051) (lf 140200686117051)) (node (lf 66527500509225) (lf 8781532987974186729532) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175837705) (lf 136350381572140) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215908654132681343016) (lf 12885426220) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 57729796874249) (lf 7010528436916257636364) (lf 57729796874249) (lf 57729796874249)) (lf 112434676557187077582389300)) (node (node (lf 1677893641) (lf 7084261372214724771856) (lf 1677893641) (lf 1677893641)) (node (lf 103915996881045) (lf 9150512901047276126260) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728707) (lf 8781496937186935144468) (lf 1728707) (lf 1728707)) (lf 14093884496544365527102))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 10201169944) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 68723839311931) (lf 116562057658446) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 8707709972986590625834) (lf 1876131) (lf 1876131))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 33538124849165) (lf 136350046027806) (lf 33538124849165) (lf 33538124849165)) (node (lf 9371810785588751548590) (lf 6936723444023752441864) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 7449960491)) (node (node (lf 114908697043081) (lf 13087703092) (lf 114908697043081) (lf 114908697043081)) (node (lf 32439284441139) (lf 6863008546213539004462) (lf 32439284441139) (lf 32439284441139)) (node (lf 1663051) (lf 8707709956493916209164) (lf 1663051) (lf 1663051)) (lf 8523800631)) (node (node (lf 10671579275) (lf 9297969740255699828752) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730989123407757334) (lf 7600923349557583544374) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778329) (lf 8707628904894762926116) (lf 778329) (lf 778329)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 3440975) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 756691603917439006) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557187765) (lf 1062965519932293132) (lf 106115557187765) (lf 106115557187765)) (node (lf 7852630117) (lf 7674692308155511570480) (lf 7852630117) (lf 7852630117))) (node (node (lf 9664831620) (lf 9663963152) (lf 9664831620) (lf 9664831620)) (node (lf 97318524510375) (lf 9371765736944066543656) (lf 97318524510375) (lf 97318524510375)) (node (lf 12953575613) (lf 801715504221143048) (lf 12953575613) (lf 12953575613)) (lf 138554371817700)) (node (node (lf 5704458261) (lf 1116998271643877440) (lf 5704458261) (lf 5704458261)) (node (lf 8929061900174174208146) (lf 113261375242286) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 61028331806735) (lf 8707709957593427836942) (lf 61028331806735) (lf 61028331806735)) (lf 136905708437736)) (node (node (lf 87421510402190) (lf 136349106503696) (lf 87421510402190) (lf 87421510402190)) (node (lf 35737953558569) (lf 9298023806540972556346) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 1098968476816965668) (lf 5973385289) (lf 5973385289)) (lf 3473693))) (node (node (node (lf 79791760605869320014209028) (lf 3490139) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104984289417) (lf 7084360459103108497438) (lf 128104984289417) (lf 128104984289417)) (node (lf 69823350956087) (lf 1044951123436044330) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074085041038983332) (lf 855787287454646328) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911367) (lf 878307491057238046) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384938639) (lf 11677319212) (lf 131403384938639) (lf 131403384938639)) (node (lf 1026930679425286276) (lf 6936642381429482881036) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7852679219)) (node (node (lf 954862087250813060) (lf 5829855753602429288464) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638464533) (lf 102266661453876) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074416656526) (lf 8707628896098669903892) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 14020088513050675216444)) (node (node (lf 1368227) (lf 810731499300421656) (lf 1368227) (lf 1368227)) (node (lf 94300641436780481776877608) (lf 109964048269376) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2056413) (lf 7010555472807673069606) (lf 2056413) (lf 2056413)) (lf 3162411)))) (node (node (node (node (lf 1335435) (lf 3326265) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 9150404799263056248856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102816351084699) (lf 116561655005256) (lf 102816351084699) (lf 102816351084699)) (node (lf 1040479) (lf 8781695105466144456742) (lf 1040479) (lf 1040479))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 33538124898341) (lf 9298023791147809767454) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691307167) (lf 8707529810309797806088) (lf 106115691307167) (lf 106115691307167)) (node (lf 13282196222757367775272) (lf 8781713131959281877052) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3288473609) (lf 900827139535339566) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132547092496) (lf 13825065004) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 99135754527527676485877768) (lf 792710503989641228) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905641074869)) (node (node (lf 84628054252196339615170568) (lf 9371657637358869921808) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846776247694688404) (lf 136351522422836) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 64327135043605) (lf 6272640672762163413028) (lf 64327135043605) (lf 64327135043605)) (lf 17114718399))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 9150539907251877609496) (lf 31338833174565) (lf 31338833174565)) (node (lf 4094124077) (lf 9298276019115222040654) (lf 4094124077) (lf 4094124077)) (node (lf 1892515) (lf 9003074050948594499626) (lf 1892515) (lf 1892515))) (node (node (lf 5167489035) (lf 3383707) (lf 5167489035) (lf 5167489035)) (node (lf 1433647) (lf 9372062969021915398174) (lf 1433647) (lf 1433647)) (node (lf 9371806279240076607646) (lf 8707610875103090622472) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16846266603)) (node (node (lf 936845489248256140) (lf 864791194952532022) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 63225878470707) (lf 9297978763947629002798) (lf 63225878470707) (lf 63225878470707)) (node (lf 59928551710789) (lf 8781695091172493295628) (lf 59928551710789) (lf 59928551710789)) (lf 16577880247)) (node (node (lf 837756402512576650) (lf 102264245534736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015642742935) (lf 9371810780636921724982) (lf 105015642742935) (lf 105015642742935)) (node (lf 680007) (lf 8560081973902582349860) (lf 680007) (lf 680007)) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 57728186064937) (lf 810734797835304990) (lf 57728186064937) (lf 57728186064937)) (node (lf 105565801365684) (lf 950352990869733412) (lf 105565801365684) (lf 105565801365684)) (node (lf 7852564517) (lf 9002857881465015205936) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794823) (lf 1116982327450206224) (lf 43432789794823) (lf 43432789794823)) (node (lf 105015240155303) (lf 105564391079976) (lf 105015240155303) (lf 105015240155303)) (node (lf 565315) (lf 1044909887320424456) (lf 565315) (lf 565315)) (lf 138554371817700)) (node (node (lf 99516071190675) (lf 13826023502) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579237) (lf 138550143057966) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465358) (lf 6493992585651732906004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389615675)) (node (node (lf 855771350710796430) (lf 9372062961325334003728) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 66524279136297) (lf 12482871354) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973286937) (lf 8707709969688055742500) (lf 5973286937) (lf 5973286937)) (lf 3473695))) (node (node (node (lf 84122371432581) (lf 3228003) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044931881915957384) (lf 9297969747952281223198) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 34638576148511) (lf 950357389721616432) (lf 34638576148511) (lf 34638576148511)) (node (lf 7449927719) (lf 1071960072789655608) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600842263877932630150) (lf 13087522846) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 12080021548) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5302198343) (lf 6493992581253686394892) (lf 5302198343) (lf 5302198343)) (lf 16443662515)) (node (node (lf 3691241495) (lf 6641512492847125954576) (lf 3691241495) (lf 3691241495)) (node (lf 64325524299813) (lf 7379562419573154644020) (lf 64325524299813) (lf 64325524299813)) (node (lf 44535523156041) (lf 801722101290909716) (lf 44535523156041) (lf 44535523156041)) (lf 16980599021)) (node (node (lf 29140078370853) (lf 83567984345112) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638710399019) (lf 1135012667535753280) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728667) (lf 9002803832771928522790) (lf 1728667) (lf 1728667)) (lf 3457327))))) (node (node (node (node (node (lf 155655) (lf 3277107) (lf 155655) (lf 155655)) (node (lf 99517145063557) (lf 6715398552731947221016) (lf 99517145063557) (lf 99517145063557)) (node (lf 94905178115550791936065562) (lf 9371900858127027437632) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 1044926379994841126) (lf 1810525) (lf 1810525))) (node (node (lf 110512261111941) (lf 3211625) (lf 110512261111941) (lf 110512261111941)) (node (lf 102816082649227) (lf 9150404802561591132190) (lf 102816082649227) (lf 102816082649227)) (node (lf 34638307647519) (lf 6051162634893771505672) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040911047) (lf 1062977062656868408) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854093) (lf 13087604776) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622125) (lf 1116992771199516716) (lf 35737416622125) (lf 35737416622125)) (node (lf 1646665) (lf 8707601870102859120652) (lf 1646665) (lf 1646665)) (lf 68727329415221)) (node (node (lf 12282175639) (lf 9150269686876188377104) (lf 12282175639) (lf 12282175639)) (node (lf 93091568025198314593222676) (lf 9298023803242437673012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448465) (lf 1062930883168108564) (lf 14027448465) (lf 14027448465)) (lf 16980484285))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 9371783742546483036184) (lf 100616656707719) (lf 100616656707719)) (node (lf 9224227824150619963546) (lf 9372081006510169096264) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827459) (lf 6936777505910978658346) (lf 827459) (lf 827459))) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 10603823134) (lf 59926403964941) (lf 59926403964941)) (node (lf 140200551866551) (lf 6936714436824497684488) (lf 140200551866551) (lf 140200551866551)) (lf 1117020816129425608)) (node (node (lf 79724190736521) (lf 13087653934) (lf 79724190736521) (lf 79724190736521)) (node (lf 864788446912512144) (lf 17046683692) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 128106595131529) (lf 846753699786588172) (lf 128106595131529) (lf 128106595131529)) (lf 9298276040563618382004)) (node (node (lf 10268885128) (lf 9664036880) (lf 10268885128) (lf 10268885128)) (node (lf 1499191) (lf 9372080995515052818484) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 8560036937906308562980) (lf 121510330671253) (lf 121510330671253)) (lf 2072825))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 9372062965723380514840) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362575917) (lf 138555109113976) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 882802288551723056) (lf 1990819) (lf 1990819))) (node (node (lf 5167489029) (lf 3539327) (lf 5167489029) (lf 5167489029)) (node (lf 61026184060967) (lf 6862972514117985091624) (lf 61026184060967) (lf 61026184060967)) (node (lf 4362592305) (lf 792708304966385672) (lf 4362592305) (lf 4362592305)) (lf 16040943787)) (node (node (lf 10134659219) (lf 12483584058) (lf 10134659219) (lf 10134659219)) (node (lf 100617462112403) (lf 9297996778346138517550) (lf 100617462112403) (lf 100617462112403)) (node (lf 59928551661581) (lf 8560027918612425900046) (lf 59928551661581) (lf 59928551661581)) (lf 66528306077753)) (node (node (lf 10478164998019837231116) (lf 9371810759746200797200) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1107986125593821334) (lf 136351656640566) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728711) (lf 9002812838871671652388) (lf 1728711) (lf 1728711)) (lf 3424531))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402149) (lf 1116979577059901470) (lf 128104447402149) (lf 128104447402149)) (node (lf 1564735) (lf 950356289807319082) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 1062947375842525234) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 878301993096364056) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221903) (lf 113260972589096) (lf 131403519221903) (lf 131403519221903)) (node (lf 46734412161093) (lf 8560145008904202862600) (lf 46734412161093) (lf 46734412161093)) (lf 69826438094895)) (node (node (lf 117110136316053) (lf 16644595832) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325524299827) (lf 6863008549512073887796) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858267791) (lf 9002749779680795328532) (lf 114912858267791) (lf 114912858267791)) (lf 16846315707)) (node (node (lf 532505) (lf 86871619387416) (lf 532505) (lf 532505)) (node (lf 31339638497305) (lf 9371900854828492554298) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007699) (lf 8707908128071660404772) (lf 1007699) (lf 1007699)) (lf 3260709)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 1026919682362613922) (lf 7084360455804573614104) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 103916399648939) (lf 9298276011418640646208) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369933) (lf 7231970444888118886438) (lf 8389369933) (lf 8389369933))) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053944579064422562) (lf 7600896314765679738910) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 106115691405495) (lf 8707493781512778776584) (lf 106115691405495) (lf 106115691405495)) (node (lf 1908841) (lf 8781505966376422457404) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 102265520603180) (lf 3288473615) (lf 3288473615)) (node (lf 35737416605713) (lf 1116994970222805036) (lf 35737416605713) (lf 35737416605713)) (node (lf 57729796874309) (lf 6494019602851450667020) (lf 57729796874309) (lf 57729796874309)) (lf 66528305913909)) (node (node (lf 12282159239) (lf 6641539514444890226704) (lf 12282159239) (lf 12282159239)) (node (lf 99517816152213) (lf 12080218164) (lf 99517816152213) (lf 99517816152213)) (node (lf 942163) (lf 7231970434992514236436) (lf 942163) (lf 942163)) (lf 2089087))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 9150449835259330035736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738222026805) (lf 16912449612) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 1062942977796014122) (lf 1925349) (lf 1925349))) (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350157) (lf 116558836432926) (lf 33538393350157) (lf 33538393350157)) (node (lf 140200551833775) (lf 6494001586253917896712) (lf 140200551833775) (lf 140200551833775)) (lf 1117020815994978472)) (node (node (lf 114908697059465) (lf 864790095440904244) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446912512144) (lf 98967723868206) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1044945627757707400) (lf 7010609501709550452748) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023543)) (node (node (lf 483355) (lf 9371729694952907980816) (lf 483355) (lf 483355)) (node (lf 34638307680295) (lf 9297996782744185028662) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269653364884) (lf 6936741473815424745508) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139654890193088))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 6715371534432717832222) (lf 31339370061861) (lf 31339370061861)) (node (lf 8389107765) (lf 950352988990685192) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 1098975073886732336) (lf 7852597349) (lf 7852597349))) (node (node (lf 79174300680324) (lf 878304191582781456) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026049810447) (lf 7379508369780556333096) (lf 61026049810447) (lf 61026049810447)) (node (lf 4362543153) (lf 8560081958509419560968) (lf 4362543153) (lf 4362543153)) (lf 68726792429645)) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 133603213631667) (lf 9298059828740921819182) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344827939107644646129676) (lf 6936768483318561112078) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13872496543862660726840)) (node (node (lf 4228112399) (lf 113259361976336) (lf 4228112399) (lf 4228112399)) (node (lf 31339772813353) (lf 9372062982216054931510) (lf 31339772813353) (lf 31339772813353)) (node (lf 1630359) (lf 1044925280483213348) (lf 1630359) (lf 1630359)) (lf 3375389))) (node (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 9150368773764572102686) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823350956091) (lf 950363986388828202) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443547845) (lf 8707709977384637136946) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198713999) (lf 13087473688) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458746027) (lf 138549740404776) (lf 131404458746027) (lf 131404458746027)) (node (lf 117111478853765) (lf 8781695088973470040072) (lf 117111478853765) (lf 117111478853765)) (lf 1076488969238724782)) (node (node (lf 954862087250813074) (lf 17047249022) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 33538930286629) (lf 9297978767246163886132) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405532684431) (lf 6494019607249497178132) (lf 131405532684431) (lf 131405532684431)) (lf 68727329366077)) (node (node (lf 352291) (lf 7822176175558769311768) (lf 352291) (lf 352291)) (node (lf 66524816023577) (lf 9298276008120105762874) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608356753915930) (lf 6567833615037838524454) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 9297969744653746339864) (lf 1368103) (lf 1368103)) (node (lf 105015911276699) (lf 1135017065582264392) (lf 105015911276699) (lf 105015911276699)) (node (lf 2072797) (lf 9002857875967457067046) (lf 2072797) (lf 2072797))) (node (node (lf 7379454317793297612932) (lf 3277173) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538393350187) (lf 864777994974527518) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115691372719) (lf 6493920521460625080328) (lf 106115691372719) (lf 106115691372719)) (node (lf 13282196222757368004648) (lf 8781587031169715273788) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44531361882121) (lf 136352529055788) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215841098488869093392) (lf 13422362668) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 99135754527527676485877828) (lf 8560054939110678544396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 112434528969722038816768052)) (node (node (lf 3825410069) (lf 86871082516496) (lf 3825410069) (lf 3825410069)) (node (lf 134702859460773) (lf 116560312827956) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990867) (lf 9002857866071852417044) (lf 1990867) (lf 1990867)) (lf 14093884494345342271550))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1143997876692156440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 33539064504365) (lf 136353267253326) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925351) (lf 8781496949281563050026) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3506557) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 138549069316126) (lf 59927477723173) (lf 59927477723173)) (node (lf 9371810785588751548574) (lf 7010510420318724866056) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 8255266859)) (node (node (lf 114910844559501) (lf 1116991674574110772) (lf 114910844559501) (lf 114910844559501)) (node (lf 30240126951443) (lf 7822239238048180518958) (lf 30240126951443) (lf 30240126951443)) (node (lf 5302231115) (lf 8781496932788888633356) (lf 5302231115) (lf 5302231115)) (lf 17114800375)) (node (node (lf 12550660251) (lf 9371756716550672252944) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730988573316399126) (lf 7822284278442500816950) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729159) (lf 792723698129174564) (lf 729159) (lf 729159)) (lf 3293443))) (node (node (node (lf 10134560903) (lf 3457359) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 7600815249972386922526) (lf 57728185999397) (lf 57728185999397)) (node (lf 139101174472891) (lf 950352989393338382) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 8560136023695180660784) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 105015240155307) (lf 102265856147496) (lf 105015240155307) (lf 105015240155307)) (node (lf 12953575601) (lf 6936777487219280986120) (lf 12953575601) (lf 12953575601)) (lf 138554371817700)) (node (node (lf 46732801155093) (lf 1135012670153392192) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061901273685835922) (lf 9371873826633658515502) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028197556295) (lf 8781496933888400261134) (lf 61028197556295) (lf 61028197556295)) (lf 2056315)) (node (node (lf 104464276209814) (lf 138548129792016) (lf 104464276209814) (lf 104464276209814)) (node (lf 35737953558553) (lf 9371810782835944980538) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901717) (lf 7010609514903689986084) (lf 8120901717) (lf 8120901717)) (lf 3490077))) (node (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 792726454291169416) (lf 7822230222052832739358) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 69823350956079) (lf 1062965521945559082) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 882808885621522488) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955783) (lf 10603487262) (lf 113810124955783) (lf 113810124955783)) (node (lf 131404458745999) (lf 819754091852234796) (lf 131404458745999) (lf 131404458745999)) (node (lf 8412670170696942895236) (lf 8707529812508821061644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 111830139851395719213236274)) (node (node (lf 1237015) (lf 6198790635077291409424) (lf 1237015) (lf 1237015)) (node (lf 64325255864357) (lf 9150422829054728552500) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071971074416623758) (lf 792714902036152340) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 14020088513050138345532)) (node (node (lf 1400995) (lf 819738698689380376) (lf 1400995) (lf 1400995)) (node (lf 94300641436780481642561560) (lf 9150485886046581620800) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1810587) (lf 7231916401692590342182) (lf 1810587) (lf 1810587)) (lf 3195179)))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 9297978751853001097240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 138001260109995) (lf 136352864600136) (lf 138001260109995) (lf 138001260109995)) (node (lf 778271) (lf 792726996664057898) (lf 778271) (lf 778271))) (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 9371810767442782191646) (lf 24741897609229) (lf 24741897609229)) (node (lf 140200686117039) (lf 6125057697579801018376) (lf 140200686117039) (lf 140200686117039)) (node (lf 13282196222757233557544) (lf 9003074060844199149628) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5435957257) (lf 107214061273134) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783081) (lf 14227767340) (lf 106114751783081) (lf 106114751783081)) (node (lf 110514274869385) (lf 6936768482219049484300) (lf 110514274869385) (lf 110514274869385)) (lf 139104664330421)) (node (node (lf 84122774184073) (lf 6715371526736136437776) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098981675319574692) (lf 138550545711156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 102762974726248130400632900) (lf 6494001601647080685604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148555360443678910))) (node (node (node (lf 10000375941) (lf 3375433) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 136349643374616) (lf 22542605918217) (lf 22542605918217)) (node (lf 68723570860077) (lf 9372081009808703979598) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990891) (lf 801737494453698608) (lf 1990891) (lf 1990891))) (node (node (lf 3020038157) (lf 3408255) (lf 3020038157) (lf 3020038157)) (node (lf 26941189349415) (lf 9372080983420424912926) (lf 26941189349415) (lf 26941189349415)) (node (lf 1581121) (lf 9002758780282980319240) (lf 1581121) (lf 1581121)) (lf 15906726091)) (node (node (lf 936845489248256136) (lf 12215148598) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 92487031319406406334308386) (lf 9371765740242601426990) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 42336231399437) (lf 8781713105571002810380) (lf 42336231399437) (lf 42336231399437)) (lf 17114783927)) (node (node (lf 172045) (lf 9150422809263519252496) (lf 172045) (lf 172045)) (node (lf 135802505322663) (lf 109963377180726) (lf 135802505322663) (lf 135802505322663)) (node (lf 974931) (lf 8707655926492527198244) (lf 974931) (lf 974931)) (lf 3260681))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 837756396002181150) (lf 57727649128457) (lf 57727649128457)) (node (lf 1135012671898730676) (lf 116009483042852) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6778560549) (lf 8707718983484380266544) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863667727) (lf 1116999919636250640) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 900812289551695912) (lf 97318524477583) (lf 97318524477583)) (node (lf 1614019) (lf 1062924286098341896) (lf 1614019) (lf 1614019)) (lf 16913375460)) (node (node (lf 117108257235091) (lf 14228414548) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638579221) (lf 139649654702126) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929432590) (lf 6567779561946705330196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523833451)) (node (node (lf 253977) (lf 9372080975723843518480) (lf 253977) (lf 253977)) (node (lf 66524279136281) (lf 1144016568389828666) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 8781496945983028166692) (lf 8120901657) (lf 8120901657)) (lf 3490079))) (node (node (node (lf 92918464454789) (lf 3260771) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044931881915941000) (lf 9371756724247253647390) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 69823216705591) (lf 116010288349232) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040927463) (lf 1098981670956531768) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600842271574581174410) (lf 1144001175226703902) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781505959783715651726) (lf 1116991671687872556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6912811079) (lf 738667308461096972) (lf 6912811079) (lf 6912811079)) (lf 9224480056519836713138)) (node (node (lf 3691175943) (lf 6715299469142098378768) (lf 3691175943) (lf 3691175943)) (node (lf 64325524299797) (lf 864790089602433076) (lf 64325524299797) (lf 64325524299797)) (node (lf 44535523155985) (lf 6936777493816350752788) (lf 44535523155985) (lf 44535523155985)) (lf 16980598973)) (node (node (lf 88253503491431971867082756) (lf 927825091356885016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064487979) (lf 113262583201856) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 801731996895559718) (lf 2056395) (lf 2056395)) (lf 3178801))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 95667712540696) (lf 125906229469349) (lf 125906229469349)) (node (lf 94905178124557991190806554) (lf 136352327729216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241820749) (lf 1062940778772758566) (lf 6241820749) (lf 6241820749))) (node (node (lf 92919001391241) (lf 3309929) (lf 92919001391241) (lf 92919001391241)) (node (lf 129205167055019) (lf 9297978755151535980574) (lf 129205167055019) (lf 129205167055019)) (node (lf 69823216672815) (lf 6124949611188743929864) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040911015) (lf 1099009158747635768) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973577) (lf 1144006675268616232) (lf 1140973577) (lf 1140973577)) (node (lf 35737416622121) (lf 1144014369366392876) (lf 35737416622121) (lf 35737416622121)) (node (lf 57729259987013) (lf 6494001588452941152268) (lf 57729259987013) (lf 57729259987013)) (lf 68727597867093)) (node (node (lf 10671546515) (lf 9297843639466133225488) (lf 10671546515) (lf 10671546515)) (node (lf 103915996995749) (lf 9371810779537410097204) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027399313) (lf 1071938082557067284) (lf 14027399313) (lf 14027399313)) (lf 16980353213))) (node (node (node (lf 872488965) (lf 3277117) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 864774696439644184) (lf 127005875314855) (lf 127005875314855)) (node (lf 9224218816401005428890) (lf 14227767372) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 942183) (lf 8707664936990316838954) (lf 942183) (lf 942183))) (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 1116979577060163614) (lf 33538393350181) (lf 33538393350181)) (node (lf 105015911243935) (lf 7010501413119470108680) (lf 105015911243935) (lf 105015911243935)) (lf 1117020816129425576)) (node (node (lf 97316511015053) (lf 1116999921649516590) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995961000) (lf 1144050653250650156) (lf 105564995961000) (lf 105564995961000)) (node (lf 128107132035209) (lf 1044912086343680012) (lf 128107132035209) (lf 128107132035209)) (lf 9150688575524852891828)) (node (node (lf 10268868744) (lf 1116971880478507024) (lf 10268868744) (lf 10268868744)) (node (lf 34638441930803) (lf 7084387493895012302902) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704470204565) (lf 8707610890496253411364) (lf 134704470204565) (lf 134704470204565)) (lf 16980582593))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 9372080980121890029592) (lf 31338833174537) (lf 31338833174537)) (node (lf 8389140541) (lf 139654620758136) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 1044931877552980016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167751181) (lf 734170311808974864) (lf 5167751181) (lf 5167751181)) (node (lf 34637904994319) (lf 7084333443002902364200) (lf 34637904994319) (lf 34637904994319)) (node (lf 35738222010417) (lf 6936768480020026228744) (lf 35738222010417) (lf 35738222010417)) (lf 16846250155)) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (node (lf 102816485367955) (lf 9371783754641110941742) (lf 102816485367955) (lf 102816485367955)) (node (lf 100344827939109294114947140) (lf 6936723447322287325198) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13872496543863466164312)) (node (node (lf 1302559) (lf 109960827043856) (lf 1302559) (lf 1302559)) (node (lf 1107989974220062870) (lf 138550679928886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023635) (lf 846766893926121508) (lf 2023635) (lf 2023635)) (lf 3424537))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 1134993975837818910) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356244535) (lf 950357389318963242) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443613413) (lf 1098976173398360114) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387271) (lf 864780748853870616) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105904807) (lf 116559507521576) (lf 105015105904807) (lf 105015105904807)) (node (lf 46734412128261) (lf 7674728314962298044424) (lf 46734412128261) (lf 46734412128261)) (lf 140203773255855)) (node (node (lf 117110136283269) (lf 16912769148) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 7084369478396991160372) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967695) (lf 6494001592850987663380) (lf 131405666967695) (lf 131405666967695)) (lf 16846250171)) (node (node (lf 532497) (lf 9150296712871999160344) (lf 532497) (lf 532497)) (node (lf 66524279119913) (lf 136351925076026) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007691) (lf 6494019617145101828134) (lf 1007691) (lf 1007691)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 7379508360984463310872) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 103916399583387) (lf 9372062987713613070400) (lf 103916399583387) (lf 103916399583387)) (node (lf 761933) (lf 8560136018197622521894) (lf 761933) (lf 761933))) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053937981793255562) (lf 102265185058846) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 106115691405487) (lf 6051171642093026263048) (lf 106115691405487) (lf 106115691405487)) (node (lf 66527500755017) (lf 9002866895261339729980) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 44533509398543) (lf 1335340) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416572945) (lf 1135009369000722476) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535120437257) (lf 765688906225369100) (lf 44535120437257) (lf 44535120437257)) (lf 68727329300533)) (node (node (lf 6715326495144419672198) (lf 6715326490739862650896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322573477) (lf 1116991671688069172) (lf 134702322573477) (lf 134702322573477)) (node (lf 679955) (lf 8560136008302017871892) (lf 679955) (lf 679955)) (lf 14093884496544902529118))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 9298023787849274884120) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738222026797) (lf 17046683724) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 7010609518202224869418) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 59927477755949) (lf 9150539910550412492830) (lf 59927477755949) (lf 59927477755949)) (node (lf 140200551833759) (lf 6567788562548890320904) (lf 140200551833759) (lf 140200551833759)) (lf 7449976939)) (node (node (lf 114910844559503) (lf 954870335466537012) (lf 114910844559503) (lf 114910844559503)) (node (lf 105564995911824) (lf 9150395804158429397038) (lf 105564995911824) (lf 105564995911824)) (node (lf 1044949476249747592) (lf 7231970430594467725324) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8523817079)) (node (node (lf 3959676955) (lf 98965710602256) (lf 3959676955) (lf 3959676955)) (node (lf 93696104730989123407855638) (lf 9371783759039157452854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 7010528450110397169700) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162371))) (node (node (node (lf 2617319431) (lf 3359055) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 6862945487022662680606) (lf 26940786647049) (lf 26940786647049)) (node (lf 8389107757) (lf 950352989259120652) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 7010609521500759752752) (lf 7047258181) (lf 7047258181))) (node (node (lf 9664831626) (lf 864780748316999696) (lf 9664831626) (lf 9664831626)) (node (lf 61026049777679) (lf 98967321215016) (lf 61026049777679) (lf 61026049777679)) (node (lf 11806208975238779568176) (lf 8707655911099364409352) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 68726792233005)) (node (node (lf 5704425491) (lf 12885450816) (lf 5704425491) (lf 5704425491)) (node (lf 6863008549520194945170) (lf 11677564974) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100344827939109294114897932) (lf 846754799298215950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13872496542763149099064)) (node (node (lf 86441664369572064459407374) (lf 116557896908816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772813337) (lf 9372080996614564446262) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023575) (lf 1062939679261130788) (lf 2023575) (lf 2023575)) (lf 3391773))) (node (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289445) (lf 6715425577628246376478) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356211759) (lf 950367284923760682) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443547813) (lf 9002857882564526833714) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 1135014318682636312) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971407) (lf 139649252048936) (lf 131403384971407) (lf 131403384971407)) (node (lf 1026937276696404162) (lf 8707502790911056789516) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1144045712696787118)) (node (node (lf 7822230218758660702340) (lf 1144052854756982908) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538930286613) (lf 9371765743541136310324) (lf 33538930286613) (lf 33538930286613)) (node (lf 1071971074416656582) (lf 765693304271880212) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 14020088513050675347548)) (node (node (lf 417827) (lf 92369177608216) (lf 417827) (lf 417827)) (node (lf 66524279021593) (lf 9372062984415078187066) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810643) (lf 792724797640802342) (lf 1810643) (lf 1810643)) (lf 3260711)))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 7084369463003828371480) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911211163) (lf 113263120072776) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353237) (lf 8560172046994641551398) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454317793767399558) (lf 3342709) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 105563719991326) (lf 26941055131661) (lf 26941055131661)) (node (lf 106115691372703) (lf 666607515399782408) (lf 106115691372703) (lf 106115691372703)) (node (lf 13282128667113555558440) (lf 8707908141265799938108) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288473613) (lf 878300895061114926) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 622636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 99135164195684672269221896) (lf 8707628891700623392780) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139104664576213)) (node (node (lf 31337759285257) (lf 9150296708473952649232) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702859460757) (lf 9150539922645040398388) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728659) (lf 8781695095570539806740) (lf 1728659) (lf 1728659)) (lf 115457101795695841518534718))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 113259898847256) (lf 1384489) (lf 1384489)) (node (lf 4094124085) (lf 138552290541646) (lf 4094124085) (lf 4094124085)) (node (lf 1990887) (lf 9002857878166480322602) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 139648580960286) (lf 59926403915789) (lf 59926403915789)) (node (lf 9371810785588751483038) (lf 7231871349203642138632) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 7181262891)) (node (node (lf 114910844559497) (lf 1116999922052169780) (lf 114910844559497) (lf 114910844559497)) (node (lf 63225610018867) (lf 100067235512366) (lf 63225610018867) (lf 63225610018867)) (node (lf 13893197963) (lf 8707718963693170966540) (lf 13893197963) (lf 13893197963)) (lf 16712130791)) (node (node (lf 12550627475) (lf 100065222246416) (lf 12550627475) (lf 12550627475)) (node (lf 105015642841255) (lf 105565330604086) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 6936768495413189017636) (lf 974937) (lf 974937)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3490127) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 92369580261406) (lf 57727112224777) (lf 57727112224777)) (node (lf 139100906021045) (lf 846754800841752590) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315693605) (lf 8707709976285125509168) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863553039) (lf 9664225296) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 9371783751342576058408) (lf 97318524510351) (lf 97318524510351)) (node (lf 12953559217) (lf 846751500763332616) (lf 12953559217) (lf 12953559217)) (lf 15906717924)) (node (node (lf 5704425477) (lf 13423370312) (lf 5704425477) (lf 5704425477)) (node (lf 1482805) (lf 116559910174766) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 9002857862773317533710) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523849851)) (node (node (lf 104464276209806) (lf 139647641436176) (lf 104464276209806) (lf 104464276209806)) (node (lf 66524816023607) (lf 109963645616186) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385241) (lf 7674692301558441803812) (lf 5973385241) (lf 5973385241)) (lf 3522845))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044931881915957412) (lf 98966650126366) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 69823350956063) (lf 1071972721200316458) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449944167) (lf 1044938474622779448) (lf 7449944167) (lf 7449944167))) (node (node (lf 113811198828687) (lf 10940039198) (lf 113811198828687) (lf 113811198828687)) (node (lf 7010555477762724118670) (lf 837768490630152236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1026937276495052932) (lf 6125057699778824273932) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16577896691)) (node (node (lf 3691192343) (lf 684626311150501904) (lf 3691192343) (lf 3691192343)) (node (lf 64325255864341) (lf 9297996781644673400884) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071970524325265550) (lf 6936768486617095995412) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 114852565098911132447113276)) (node (node (lf 1466531) (lf 837753097467297816) (lf 1466531) (lf 1466531)) (node (lf 1531963) (lf 12885524544) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 8560081975002093977638) (lf 1728715) (lf 1728715)) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 102264782405656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7010609527555859234970) (lf 138551887888456) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810641) (lf 6936768498711723900970) (lf 1810641) (lf 1810641))) (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 109961766567966) (lf 59926403964965) (lf 59926403964965)) (node (lf 140200686117023) (lf 6272631650169745866760) (lf 140200686117023) (lf 140200686117023)) (node (lf 136904835915945) (lf 8560172060188781084734) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44533509398537) (lf 927848737299611694) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524493969) (lf 1117009263874179116) (lf 97318524493969) (lf 97318524493969)) (node (lf 128107132035271) (lf 8560081960708442816524) (lf 128107132035271) (lf 128107132035271)) (lf 134705544077493)) (node (node (lf 84122707067016) (lf 7379454313390888255504) (lf 84122707067016) (lf 84122707067016)) (node (lf 1098981675319574676) (lf 139650057355316) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 102762089264516544363790356) (lf 747687701855387684) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2089213))) (node (node (node (lf 11074117765) (lf 3408201) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 138548666662936) (lf 57727112241189) (lf 57727112241189)) (node (lf 8389107771) (lf 136353669906516) (lf 8389107771) (lf 8389107771)) (node (lf 1925315) (lf 6936777509209513541680) (lf 1925315) (lf 1925315))) (node (node (lf 5167521805) (lf 3441023) (lf 5167521805) (lf 5167521805)) (node (lf 26941189349391) (lf 11274649640) (lf 26941189349391) (lf 26941189349391)) (node (lf 35738356260921) (lf 765686707202113544) (lf 35738356260921) (lf 35738356260921)) (lf 15906726059)) (node (node (lf 936845489248239752) (lf 13087719478) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 92487031301390908245950482) (lf 7822257252446690033710) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928551710733) (lf 9003074034455920082956) (lf 59928551710733) (lf 59928551710733)) (lf 16577781943)) (node (node (lf 499733) (lf 864770298393133072) (lf 499733) (lf 499733)) (node (lf 855784546461073558) (lf 12214435894) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974919) (lf 801730897383931940) (lf 974919) (lf 974919)) (lf 3293449))) (node (node (node (lf 11208417415) (lf 3473749) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 86866519228446) (lf 57728185999369) (lf 57728185999369)) (node (lf 138551351550138) (lf 1044951123033391140) (lf 138551351550138) (lf 138551351550138)) (node (lf 15906709733) (lf 8707908134668730171440) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 1134996725959720976) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221927) (lf 109962437656616) (lf 131403519221927) (lf 131403519221927)) (node (lf 1630403) (lf 8560136001704948105224) (lf 1630403) (lf 1630403)) (lf 1957999)) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864371) (lf 9298276001523035996206) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644899552838074382) (lf 738671706507608084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523833403)) (node (node (lf 253969) (lf 711652306961285144) (lf 253969) (lf 253969)) (node (lf 35737953542185) (lf 113262180548666) (lf 35737953542185) (lf 35737953542185)) (node (lf 778333) (lf 9002857874867945439268) (lf 778333) (lf 778333)) (lf 3178789))) (node (node (node (lf 110510650499205) (lf 3309923) (lf 110510650499205) (lf 110510650499205)) (node (lf 32438747504683) (lf 6863008537417445982238) (lf 32438747504683) (lf 32438747504683)) (node (lf 34638576082975) (lf 950362887279837232) (lf 34638576082975) (lf 34638576082975)) (node (lf 16577798375) (lf 1044939574134423608) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600842271574581174406) (lf 1144001175226966046) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715618958) (lf 837769590141796396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893181639) (lf 6936714439023520940044) (lf 13893181639) (lf 13893181639)) (lf 2007157)) (node (node (lf 10268893331) (lf 6862873421732043227152) (lf 10268893331) (lf 10268893331)) (node (lf 64324987297813) (lf 7822284277342989189172) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 9002812830075578630164) (lf 44535388905489) (lf 44535388905489)) (lf 16980549869)) (node (node (lf 88255274414894044227608610) (lf 10200907800) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638576115755) (lf 116561118134336) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 846767993437749286) (lf 1663131) (lf 1663131)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p25531 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc43a6459f8b16167a406c80d03c22c4a7c5c6931629146e27d851a9e8b07c41ce47b5873a3d141cf4007800e21d43da4db9894a36e24f8c343094227c40db81b91f1516b638e85ac9e8b010c1074eb58b9a067a3e4c8430f9127f60768eb4901b2034531486190ee2182406c7a5101927e602e80fa909f22ec427480d962606d455f880d07d60f4c1ef8b0515fa128c4f8480d96262afc7cf880c93e31d8422b8f4490230c3c4d2480d836a18540f381e51e3e28044bb89f51d8a1cc44fc86930bb220345b581d702ea035407480eb0f3e18844f889fd140615e423a87fb0dca2042406cf1f13ea1cc40da84650952129c50189f10c361d3444d88bb101a22e43fd879502ea1b940e980eb13f93e7e58981b50c2a060431081d31eaa3e760f389a49eab06047aa4f3b83ea3cea3fdc4870ff53e6e2dc85b7076537ce2c585d502b21c3430585a09b730d0c7884cc989523c3242bccc91be608f46dc45ad8b22185c2d648138302074c0d281a101be204a378cdf704be1bc2409c15b1ee5204630d8813102221dc4508857117e156c2f387968ff7085c1d942d185a2230444787fa9f3316442d64f978e963e267c488ae9f2b1774308858b02a61c1c2d08f939eea1d2a7bec58b02a63df27c8c16702be008a7c7c18b1f1b06d40ed4f8b830a0efc7b98229034605840114f89916222721e0c2d3077f0efc2e783c09f0f1f5443b88b49f0b1d6c3848f8388721dca7c0c5f30bea108a7bfc58b1efb1c1c2d04f7b8ace03f27a0c5f51e813de62528f329eef02240d24f758d3a22727b9c07b00ea008a7b8c72f1e39203e1d78401101e3dbe458881e9edb1d5c7974f6b917620327b4cf391135219645d88650b8520c641988309ecf230442ac88f10a9286e39883d114353d96308858b0e0e1dcc0df85a09d5f0ccc7574f6389522daa2d6c1650b593d8675480229ebf19941064f5d892e3d6c02981d89eb7125c7a1868b0362008a7acc49116d53b4e2c88ed29eaf06cc0e94f55825a06927a9c8a110211f1e45087c69ea322ec7a84f139e2622e27a8c82b099d3d3e01e81691cb3006406842cd859a39627a6c76309521e727a5c5910b5916a62c885a8813305241a74097812e002404c4f498686107a7a3c75b08661dca7a2c34308453d0e24b8f418316075279fc1b301be074a40ac83310293cf678c885a9e771afc1474f39917622e279bc4471e1d3cd639c818b1e670d0c1e14f318c361ccc23987909e5f186c39984890f213cb639984731e393cae27f852e9e5322c44574f2791663c842d0485d90ba1dcc45088b29e4b216c791c8b1107d3c86450885c9e3f128c0c58b6a9e3b186c3ab8f0f0f223c6e4578f19916222f278bc18103413c560c281a08fbb21dc3ee47cf91621f3a789c8bb10553c460c2873d07853c3e3ab87729e1b06045b5468b83660752100c03304011a2634586890ba13c2e36286ea912f07cc34588969e1300f406847cb90ee1f2a064c03d1d520322783c65f0d4d3c0e0fa8f029e0b049c0644f0381520a42440c8810fc13bee3418efa9e03199c36d4eff8e8a1a52069c0b30c05033e067800b01a53bf60b5819107e93bee02d82349da307dc7684ac585ba1a0c1348ede95832b0c56083431589209e44688269da305241c88ed09df31a8c3a94ef5815e3bd277bcea901a120e643a88389deb0b5c1474ef38fd61f7a778c4db0b3613aa2d2c5a502e13bbe02285a702e1225e03082328d87011436147b78f6e225a776c1b9036e008a775c4990dd51ebe3d78006867b07ac1d4833c9dd31ff418c4ee783e2010c1c98212900722a44014ee58f3612ca27bc4dd09ed3b8e03085d09dc319f43534837906e22564468894911722044454edf80b608c2440c8ab0ffd1fae45487ea8fdb07c4023867104211ec63d887ec8d7b18a43db88808adb137c02e856d0d0a140a35dc6bb0d7a180a3fec7eb11521ff276ec1f10cde1bec109800d06a11d463c087510e451fd645587f49dab09840f882d3100a083c315862d1da92016004800b046218d414747b38f66201276dc4dd008e19c42794ed989ba011c33884f49127224c3f9c8a90fe53b5e35f86d69dab08c4009828e9da7184c2d64ed18df60d4a44cc1f1008e19c410747e391321f8a767c6c9016a0a4243dc7b110f618a236ec6130c411b6636c862d0db91f6633e86a481ff170c3ec88a110d103f607e801301fd27464d889d10e222762674cce919d615146454ecd809e19e410f4ecb95da2bac3838ae69d9309ec13a86650d4920be44f88a1105d1ab63568a9e9d8f228c421c88f10853b162c386208d5b295c3498ab28d571ab431586aa9d8716442e84ec18d8e0a3a75fc6c10dd13af63b387650c8d3aae75581db1d7706cc01146c389ba169c33684f68d831b0c36086028d3b22c442d469b8d3a188c34d4eb990ba22843e84eb78a6a15222bac58109fe15d275ac4ff0b0215c2759c7610f151bc66568cc504923332377c6f10c6a1bba758c7dd10ee230a757c1ad086e1002756c6c90c05108620780b30521107e2108601083d3aae0c381b103b52ee633086a496d706d40ea4a1b86660eba2efc5dd07ba1d2a1f0c58b0b66177c2d043d587c20f545dc83cf17050f865168a1b0796284a1eac3e107aa2daa754c0a70156180a753c6410c5a010c1094ea582920d42751c1e90401) (q (ReplayFast.packedGroup 6 0x286a835cf691e3141a679c8f18a0cf3e5c7c247f58fea1ffa832c08d1f9d414e8298528a0c71d5c2418fd31e361e427c0c48d08a60d0c7c041738faa208a0b6c173001a05b2830c7070e95417e3418234a08f0c74823505d815e008a7c7c49708a606d47c78343077e107c21182e9015e3b023edc7571e4d0bae36282eb051d15763ed855ca0b71d7c2408790a0b3085413d505790e6177a82ac0a9051d3f0e02b8fc2a0a700ec27b505189c2180a804c7092011413e01f8212a09b1cbc3a5504b844609da824c6b90c8d411e111827a9f071d6c7c1504586861d8c211504390761fa2820c66909e540fe0d980f103a540f644681a69fcf140c2e8454f8b3a3f9c2a74f758b3a3dd43a3503b90ce229281cc17b1eda40de3998869117d40d63308bb9206718dc39144ef8cda13ba818c401104b209445b502f8df21c8a816c3d10e9540ae3b1879ca05313fc2b750279e7e3eda812c53510d9408e02084f0a04319b427a501f89f622ea80ec0ef01e6008a80dc6931f4140663b084570f15405e04381a6a02b021c0d2434d869a1bf27ecc7331fb11a863508646a02719c427b50118b9e0692807c05704ed403627186ff0b51402e25781d4a0130fa43a5500790aa23043ca50059f261682801c04109e53fd67fa88c08aaf155c7b3878ea003223413e4fff814a03327fec73d095e1e723edc8550fb53fee2e0874a9ebb12ac7ae4ff9917a3ca47e94ff78bba3fda77ac7671de93fde1f48f649feb21542ad4ff38eae1cbc3c74ff18b1614bc29884f909c61f1434e859c8d8300640b4456b8d8215ac29c4f9f87ba3e7a7f7c4fb0ab13fb601d84f09fd702940684fe99ece155a7f3c84b10bd3f960c98cdc9fc73dac50d4fe18aba3d9c3c94f258c0e1394792859e9fbf17b44614fdd828e074a7edc72f1fb31d5c3c84fd783a606d425948818cda13ca395cf750b391c96395862f0e4921be440831a800f001c4374fd58ebe1e427e9c6110eb610fc3b94fb984460bfa7aec223078d3d6e05480d09e6f1b141484ecd808e19c410948bb8a6a155a458c38d04ca0f12455c343077d22a62d48f4b02ce13ca450c04509e5227e11183be91231a8c298488f8e721d4a446c037007616aa444c18d10ff01642e8487d83163d6a43cc18b1eb91fee39987fa90ef0df47dc481186162042100c65d040121d63088f369067092c766480583ea201210dc1eb04350cfe0f7833e868307bc1a0421f83d6087a10ec1eb04390a060f68280850707b414144e989b613a2275c4db09d507fe0f481fe8ab318642ac45a18b1616822cec58b0b39168e2c585a28f23186c3c841cf8c3a073a3c9c61b0f251e3e30d878e8f2f186c3cb455f8c32157a2aec6190ab9155e30c85568ab718642ad420383d2080a0fec1e903f9209641988248bdb21dc2f6486790ee219a3e1c8770f851f5643b87d4906b22ac41a47e191561f82425c88f109521a64508868828722840a148739142227a404c8a1101121ae458886a908f22c442348079162201a37ac8bb0de921b645d886c903b22ec40e48299052222241dc82910751efe43a87be9033223440c4871915221c23d7c8a90f5d1bd644886f48c5321f4314487190f218a2437c87f0c5117b643985ec90db21bc2f6486b90e217b22e1c86b0b8521a643485c290cf21b42e147c590ce170a0a1c7c502853f4633c822183d608823a8c6610ea11e5630d87948bbf1cc42ef409983ee026277dc1f31df53bd60fa8ef49dbf07cc76f4edd871e3b72760c1f51d81084e0f88212842307c410844ef89ba13ba27ac4dd09e91bf62ca86fc884307d4210414b8b2e052a106c1f10419083e0f8820e841707c4105423383e608ca11ac1f304690a2e0fa828a846307cc118422f83e608ba116c1f3045916ae2c885aa8b5f16442d7453989c214e2278c4dd09e113ce26e84f28a07137c281428d83ea0a32148c1f505210a3e0fa828e86a707dc1a9435583ee0d521a8c1f706a10d3e0fb834e9d4b07dc7524fcf830a06927c7c4a31f1d2b160f98ac49d9f07d47674fcd82fe067a2c1c4ff0b0614ba7e5cf3f00453f260748fc7836a129c0eb4fc59ed21d2a7e1c035011d3f062578f409f7f05dc1d94fbd8b9e06827ddc6ff0ea53ee61bb837f1b8d3ede0d081a502ba3dca793c7111e4d3ed60448fb3830206927d8c8b5109b21dc4264f278b1618442268f269f5f218445a4f2389f63adc28b8f23108d3c9e3b981591e4d3c96792851481bf037c07280229efb17743088f7c9f5b17342974fab87b61cc43a54f658e5e1d5c308844d0e123e5c3b948af913a1d1a42dc72f0eae1754383874b113a22c442d88af1ec93d7e0b28f14922b27fc0a98b1c905f20bc267491383e23d7a406c79f1626203445cc1e513fd20363d28b13157e20341f583d307be2c1457e8185122624540f081e70342069453289a702b63dcc0d98812901b2c4c4068431157e079c45c8fab135218547624fab8ebe11b430a8ec51f56204478984ce91732c4c4068abf164a1d7c2368fab117222ec44d8b21162a1cbc2ec86930e993eae30d87910e5e2c82406c80d1615210645088408faf20cc3eb4fa9830202240cf4f5191720c1c7a84fa78e9a226c45d861b11721e4278cc75f0c3611f43998790903f3c6440f4fa58ebe11f47574fa3827a074c03a807b03623aea7d0c3db1f3f) (ReplayFast.packedGroup 6 0x1474281516d836a074a8b2c181034a3cfc7b951558b26137c39a85d092c339e469285451ce924e67508968925f2584497870712712586386870912c140e604386a890bb1c4442e85a09d4325643678910839745943d587a909ba190c318861d0f4645a48b0895b12ca25644ab896912da15ec29a84fb0e5e18342ec87570aae1b9449291550e42257c2c5870709ca40e42ce893f10b2125443281cb1d414556309916722a945ae30985a8a2c3138431f84df0c7216148b08570a2d3137426f86390c62161c294852b01161a9a8b3c4dd0c8618c42d585a902ca1c8a8b2c1df11b1458e3b4860292931d7c3ab8948a2c303b4375856ea2bf35ec6c4835b1ac945763758576a2b709b4107515992da455e3728924a2ab077447651539952091c6e650a9a15206928a8c1f9219a0ad486d4417882e180a8a7d14d1c5a0aac70e514d85260a7c724514b8fae07128a4c59309be1de639e8778a28f1d843014ca18b26137c39c8779830a174229bc3bf044a089c7768ebd0845038e07185370ae11dc665090cb0ee2373412c8ca88ee3432c6dd46a18c2616aa2d3c5a709e91a7e34f86a08bc31dc42f0877885df02bc36282eea0d717748358f9ea28b010433484f6a28711fc534513785160a3400591369e7702a479d514183ee07d4213483383d620ca7e1c1311f8544fe31a828ea27b07d4148863f004544ee00780d0a273199410750d1807e434289bc62d041d44d6054828aa2671994898c03f041d44be341822ea25b09441548abea257199413891298072083a88ec26b2239449e3f387bf00d144963df87e6a24718d436b409f852e027a890c52701252a1e241847d150d2f565ea8a9ca23f2a045dd8ba789062e9a88ec68300ae08ca88dc6b10501446662486e5186d445e343822ea22b016c1165113806e024a888c0570461422602b822c9de7015c341823095a72b243728ae48207040c02680688eef1ddc52c848515a51dde245848714991ad635a86b721121dda167cef3059d443e32d86f30e2529fe23b847308da29fa545c48908fa2a2a882c04f22092f5623d8bd4a21b1a1c118510b809e0882884c6770d2d0b3e02882cf2209441e0cc8068a20b19ec10f51038d2e20a43f851018d0e3b7a87fc02f03f933961b783731bbd329e653825504a6339252ec48109162972653cde104be329a3fac19d031d1ace1ce85a707350c5605782e9051d027e04f86b305820c543fa828085df0bbc14750fd80da43ee41d87c0a137126c84d47938dca1e4a87cc32109b1399601a81251ffd370e732837306ba370a732cdcf06ce399287bc055033a437a292c5250cc600ec27a454f8ba6153a87ac147015a008a879c18b092e0762878c07b02c6067a877cd1d1b6e0adc72b50ed8de60cf2875c03b0cc6149427950e98cd61b5a873c03f01a13da63978f68a1cb0b6414750e3a19637346d282471951432e865823b04a632e2865ccdb047a3812656c5050d4932866508251048a097464e4ca19942095c11f8cac9943432c65050e18d8a41527c5cabf1f162c8286fc03701290e8e1d1814906a943760e686aca19b43748668d11053e33fa866c2a5219943766998ddb053a38ca86dd0db05420acc6d950db9a2e0a6c68250d9801600640b550d7801200540b550d5803a00440684d2d9a5a435471c82a11a6d435615182b91a2534b67458e2f054a34b2869c1bb0c054346335820e921b295c485c1dd13dd2426484890b06662432867c66f0419433615b8dac88433b3c36284210c05432e1258d9ca19309b410550c7803205c26bdcd7b218e37141bb8d5ca18f0dd41b98d7e9af7399c6bd837f1b7d431601e8170a187183c06381c49deb06d4211841f1dea075a7eac72f1fa903c607a80f10045430602180470b5542fe31c863f0dd942ee0f581ef076117fe0ec85ff0b9a15da37dc61321721bec75290baa17b199c39150b78b5242dc7a550bb8e4619b42d550b99e9616a40a490b7808a05a285ac5f30bea10927b4c74b1ed21e3a859c00901953fa601e80410b553aee37284fb0a6a3fa43cb40df830e037c073c18703b2075c0c48eba81c30384073802280ef01f403b8022a16300fc83b50af8eb61dca856c0a501f520fe27d8f250a2a20fc42381bd1d6d42ae0da81d6a15317342964a1b9e32205450d41878362061c0ea50a786ca0eba821d04309d1429624881d6a147061c7ac50a18e963e243bc43839be6056421b833307053e963df8886903f3e9440f8f18a13f14d42ad509d82b2365284dc0e903ad42660ee8ab8a12f17ac0e25095893603a40ec503ba0761d32849c585155142462c3852ea11f03dc0eb508d8c7a1b5a845c5390c05157606e855d039d153e30384e50a9d42262f688b4a10f1cc4836480b8b420e0e4058382a10b1b3c3ba50838e621cbc5e750678e12419a83ed07d210a420c70f82b31a19421614982a9054e3442841c29b053a347283ed07d1b6e33ec1508da8a0fb41f467c82ad1b59420614982ab054e38ca83fc29b053e395a83ec297052a33fa0c7c145031d41ee02190798cde084a340c04509ed147e28f85d08cff1a0433f85d0a0ef19ac109507589ca167a839cfaf1e1d26ce38689b2966b12242458b349f8b1c243ab8fc50f2141c62118ec1083d41be3678e9c902b2054462506d8baa1c1c3049004901721844054a1b88fa))) (q (ReplayFast.packedGroup 6 0x184c5c08adb241e113434987490e9e227445187d10a8e210c90881c4a47f1bfc3848ed3145605945c0523d830a3dda91dcf751136138c43284f90a5548e67e68022a46f19a433385a8a46b1c248165233807a05aa175c2eb083d47a63498ada8e930f9c3a44f3d9fb63cf47bf5075850a0bf242ec60910b940ee21584d88ebb01f409c44fd86461362038c6070baa162c0bd87310c3a1a4c395901b23d240ec44d889d09fa3dac79c869d075e45c483a875d00e148c60298022a0c31754830522f80f6069a916c5870112461c2e68f76a45713cc0d34f478c121c1c3a58f891e8d406e2ec901aa45300ac101414b836e052a913c081244b05840d34bb98cfe2ee2911c7071e8d48863478006904717b441151978b9a0692408c811232e268290fc6cf160513b602d80f8809313b44468fe92182012280fc57b203d4876111873d095a0f1a7bfc6091efd1d263498748a43718247a3521998221a4c57152178b0e1b7290ac0a5027d480e39e81852056158c2e84547908e3ca42a392030bc1151e30687750bce151a7fdc5b91ff5484e2b685d0a423151428a4ba789122e9a907cb8107ce2b6a038c14100e1481e2729206a41b2edc1ed8adaa4172edc5c08bf30e623e4a904cbb707a22e02903c5d50c0e16722a4c85910be3ce442585490f2147d639e84a52055468e39890a09eeb17547ba41af8e5e06bc241875f23d245c445e88bf1ede21cc3a3837106be10028cac6c90a713fee4398ffa8a9b480c2a65053a3ea468c5ce4b6787d20f745b3500d84464652795d16b20821e2a420c58109fe414c795474f90e621043a7900d0a2948161118274a407138c37f916aa403161436e485d82aa21723a5c73107ae1d2a8ffc535068146ae30691aaa3fb1c1c3b948258eb6183441251cfa39e1ee28fdc6330c8a1c8a819c62b206547e673e83791ba53e0e8188f82a3ef18c43218722a3eb468c3868c40a3e71a2411951cb8c56472a8f8c6390c861d048c751638c8618fc27091628d4b18c431c86a4a3df19fc352515d8c72137c31f84e122b93a0e7428d270a8a3a0a8ebc75f23ad47b6319863b03e607c48f5c6a504ed40162ea90048a93179c2a45013878e0efc39d8352808f011c8094b6d87d20f745b651e98e5e1d7c2418fa6880f010c10841ef83da07bc2035077808641da1d1c3a30739479e316862f0ed147960a48352a3c718cc32086d6a3c33b6c8b551df8dee1c8c3158740a3bb08b4117805f0d11476e76988810d4113ce291888d09e54236317908ca3b31afc14851d79e7245c27f2c66d1fc9475613e82750d062ee28e9c1490845474618e84d89eff17547bf51cf8fd6086a2b0c5610c0547361ee8b6ea39718d436951c98d9e2c928e3c5850a714716316863d0e4542f68dd90bca38718b431e8720a38317542ee8a38a34f1cc48d351bf8cde44c264dce851b9e095c66e466d832a066464d44f78cda010427b51bd8eb61d5c5f551bb8c5e18f43694fe59fca36128dcc3d120cd46de35f828c9fbf1d7c7ef8f18a36b02a406651b38d9e112c2f051b18cde08427e2c72f1f89415e82b88b2873f0f7439888731ea6177c1d786ff06620e7a395c6930c0e1394395500fa01e09f28d7c7251b1120968d5843d04fe20928d5c75b2355403e8078090904b209420151ad89063f528d5c43d210946a636780c10a95469e3978bc88d0319a4340502d8e6240b229dcf290d3a18342ea87070b3a14ec1a051a58cde1c8a8d1c7070e122e5229dc53b0edd468624a90f8810b02141028274a33f09fc201519d829a43b28cdd19b07ba0fa45b4519b94220f4450c507f911a067a238cf890e9111ae238846b175d29fe53f907f1525466622187090ee53cae2c08f2aa32f20441868abea32b128445551938d9e2fa27c9cf9307a22eda738c0a90045389e6de8f9f1c452dfe398872f17750ff61fe87090e0e2dfa1fecb850e1a300a1fdc3fb1c7239c41fe8e8a87f70fec71983f91c4d0fee1ff83fb1cd94646148862d0425463e26f85930ba13f360ae8fcc8e571754395518d9e0e197c891434785be0b6c3ce414b868e05fc0a5518b8b9206828c4c1f703e60f12727c5c70b2a0d4c1e244cb9ca2396c2cd8d768983130426484c3099a393a260c4c11c86132c73944c1898a1304720507f88d641fa8c3c52f0a56198c27b518580a600d40494701a2e61d7c21683330c5322f47b784008683162c303886a83931cbc42781c922ed01ce0b2901680e31c2c38083410f6618a2000c071000201ca3a4c7490b6e1d3a84fc7951ece427a395c72b0e9d460e0c290149f27176430384e50e1a3e4a8c0c4a716d507260e48558a2ff1604310517d8d9e298a8b7c60d09ca45ba8bdc1d70bea18828bcc18b09560762763cec70a2945de30d8f3910ca17948b851758b0a1882876c60720e90be631d81f303ea190437482f8a0ff119c2368a889e4b174c7924a8b88e62a2a822c35f21d933961bb8ce49f3f0a4c83f46f5894a41122c7c5dd1f3d050e2c781428b1b163437a45a78cda169a798c7571e613f0e1338fc28feb01543fa50e58d8a4392873c0a921cd432601c90c8a017062c805420183d208027acc1811eb141ee1cc907aa2e71d7c23691718e5e1e4229bc343040e081429b516f8e0e3e4e7c9859c8ad7180c058856a9ef31cf47bc4f978e5e3e5c787451d80b2) (q (ReplayFast.packedGroup 6 0x22ac16984d89e673c547e7803702e1157627d855c8c530ccc3148f189de31d6c21e919e9bbf1d6c21f81ad0801371626984d71c8503fe30e84fb01ba03fc75d456b8ad61e726bfd0f524b115960c5873d095e402c7e092590d1617ec31085d10aca27e26bec7391e65018603082309abb1d6c818877288731d6c19984391f0520de309888d23b5149e147848f052113d602b8527012e444c0d08185223913a63cd82f50ddd12e633184f486ff150428784e886fb166c77888370e290de644b823300be1742167c2cf04050d8e7eb84b886c30d8c1bc837f06f60d846bf43639aba0d8c6ef836b1b810d8e1b1837d1b8935766ae8d6106ca35921bfc3791afa0da46ca437986fe0de41b38e6e961f10c42238b0ea19b433486d82b9054633e2937c6f3067d4496016912500d91fe632882028fe30ea4937421f8476080a001c7f10ff2087c0018280a11f126c847528790b243b2942c14d1e2905ce0b981c4a50706040d29281a2ca04b40d881d2a4ff18dc1a951758b0a45d293ec18301ca074a93dc1a709e61b7293cc01d00220332187c9ab061e2d228a5d14b10c549de0a381baa13b1c4484e527583e207cc13a5125a24a0802939c44d16d149c613e827700ae08d2937c7eb1006442c313833ea1f7193c288800121f613a2936c72f0e622dba87ac1d5034a0684029803721e949ae01c82118cca0842934c0af0515499e2cb859102e149965678693171148fe321801106a605c4877cfbd078541fe0b1907e9f4706047d144078732101a29bd0ef247d089e24685370686107c1df839b073a089c1128f910e3e1c6414486468a6f123429b46c78d8e0a42733d2651b8a39bc1b68e66a4cb49946ef835b1cf949961ac83611ba5498e02882c3043d49866da8dcd048a367a6afcd5f06d6374a877d26121de0a9c1548d32a1df498469082b321dd498615a82b70556347291fd261247e33ec15c90eea47f0abc91f52619b7a34141568dda9fcf1a247f3525f828e05a292ec5910b2a1ca292dc1811fae49622ddc4bd00e115562dd855510d545d607591750be217d42b885cd03a503fe2f585e501fe073a2afc7951ece157a92cc18103b1192e013864b0a8a495e28884e8a4ab18dc11a52539b0236241bd8d5ea4a305642248cf29027204c927c1b122c9492e2db8f1ca4931b24147524787861cfc0d284d92487015c1338230810706140d2808310f129fe0c28739231111ae2358a7e869b1cec1a650ed8ba643b28c2c125230914de0f885368d6b1ac435a4ebb8af63aea791c57b1e452f8e3888be2a47f0ac467f523b8cca46d60218212a0ef41ec83b878a8ecf10241e347378eca1d9c34f8ebd0e6e1d4a8cec76f06e21dd25b3c7570ee92b662cb859506a11fee1ec87fa942f2b1c06e8ad88dc72d9c50683d1142d036606c86e3000d45be01f91b4a0a3122c7ed4f938d9e152a795c59320a122162fd8888906b20d4442494b863e038409c4509895a0d1c1e341c9a2de22f2038c1e117ee3cac0e481e10a1248ec3cf8b7f00e23e4c5ff40718a12185491f86210b0a078491d879f16fe3cac2ec81c917fe302c5db894f12962ff4244817b09f601c48bb8adb10b2467480b523b9e56072491f81e10a12185431091830af216145ff8adb17fa3c54816c69309f63d860a68f249e57078428486152485286e2e481831ec107260f08bf7248e492428481e1247e48ec3cf86dd0af216140e4879f16fe302c0d585d90a0a2edc5fe817b205a122427d8a1b0dfe45dc5e8916b1da61f343b08045029a492c79541c99136302c5db8bfd091214d40e4524983c22fdc2848617247e061487892470a0a22040a681e1247606ac924889d0f9e49345894f2b8c2e3caa924c50903c248fc91d9183248e1764924872f0e9a2b6a924d24903c2302a926c4492185492e21590c3162549263cf8508a48f14240f0861724873b145f9523b8b5a2e023a6c69307ce1d32758ceb1039d48360d381a50b9a461c022852a80e30f6c038520b82fe056c0cf413f817204fa8b7cf6f08054416015865704054166031827a8b4f01142d34ff1940e0c144ff4fa7a0b20eca440c5ab11023d2a0e4c5d909f607227bac72f1f4d339e021820a8297056c0a5485f816204e23a3c16300910f260fb81f3079104fe09c813f01aa15e42ac446b88ee11aa2a3c71d1da5055e0ab80068a33090c882450b83ee07d420f450983c230240f08bf70a8e078430e860d247e1464923858b0e0e17543a3885f09ca2edc905859d02f61cc442c916f1eea219490684fb0a161424043922717fa13c42c28ce68e8f1c1c3068bb70112161c2ea858b0c3a05ec3988ff10e8e1a3491d485f83c22fca28cd23f0c1a07840c2918324861764923870709ca2b6c2ce869310be069442180630a31491e2a3924583c22ffa921d23f03c206147bb8bf28e8f02243a3868d1eee173484845bf87ce3d9228cc5d91eea16fc28c451789f615ec28b451b9086146a920c51b107a213c79c8559039a3f6a91fc1dd03c228aa2a3c1e117ee1b742c381e10a8e17645f9454783c207743a187ad14561b742c38585247e18342a3924117e618745fe8b81176e13ec226902d02f61cc444d889d10ca3ca42f28772a4831b742c392118c26059481ed03d23b5151e0d586dd0b0e15e47af818523061cf476190f109f2476c0a68bf30c1a) (ReplayFast.packedGroup 6 0x459252fcfcf14be06040ea81d301d212ca52fc6d91626299c52f917d08d612d47454eab8baa1c1c8d14e59807a39640b548b99d5622e45894eab962a3aac3d58b209d5727fc7828ff522ea3aaa7fac7a3164a1ea4591872f23523d0c2f383dd1f2a2c7436e85791fea45c457951a98bea3b147555171a1363aaa7facb17163614d439787571fea15844d28ff3242e22f458e869d1ef92ac62298ab0a2b7145c09fc063027d445e3ab910d8e66121c75d4f5d83161ce47ae51038a6a21b494350cf83be298a842cf1d1fda069a83cc3dd0d453f9e3d48b129dc73b8c7f3498b83c2262a828c1df13493f8616b92689d5b3ab42144ef384d63bca7d8c18303493e6e24a91109f270e5486747fb82ee1fea143c28708511cfe31b873f06a60f0a1c1c70d07a20e0a7c8c02d24ad094670282511bdd3d9e8fc8cb2859737c46a682cb1c3d3c9e17891169e3b01142784f0593fe07745314eab83c626924bbc1df12ed370e37288ba8d370134288806d1f4a1a6a63ec35f24dd31ee09a80ce98c7010477b4bc98e8a144c12f869a82170b7c886406b809a00b432a850f06fe042c0354bc783da028402687ae978b0fdc1aa4833849619e42888655220620ca3f8c1410fe12f0e0528f04978300e48ad4981817a031c4c04bbf8f0a1b625dec6991f4a01ba5dbc39520f11c0e92781d28b1b407475543378e621c0c19b858c89db0b7427648bb917643b25d4d00b0c023ff25b4c0e922f104fe27d8535027e3ada59bcf9b0b412c0e3728fe095af14d48d44a8398fa31ec1d48c629433129c78649b78c22113c842493d82a6167a351c5e7127a1ea45db45e78a7628640f28bb7136e2f143d18bc70bce2f0c29d8a191efa3c8445987070c222f243518f0e936f414449ec53b03ca286245dc859109e407a425cf6711751f4e07480df1fd2223409c456b9ec612a43b185cf0ad6075a2f3cbbf178e2c0c22786110b7614ec50c921f018e079436e8bb70af216143d18bc1179214d43ab8f930bc33ec43ba454d8fa61f5c42588b70eea17842f3854c8d47113c581404982ce01222ddc53b1432078c4db45b78d4614ba2bfcf911e95153e30b86028a77153c5e1853b127a24fc36e81e103ce2a0c94189b68a9f2b5c5e4857f178e1d5c29d86110a9e2da42208f270e2216dc0f08f1d150611942368f0d175115fe29d921b0f4a14ec5e2893d127e185431085bb25062a0a2a7c53b127a24fc2a789b710260784541454f83ce14ee6e189b70a762ef45df857f0a762ef48288bc5176e1ea45e38dc3136e02fc59b921117861c1c2a74b3795ae2f245db87a9178e41445e28dc3136e1d5c308893d127e2da493987091e1e22b479c91708a772edc5df8ad717921ea45e39051178a370c4db8757254a186c49e893f166e1b745e1853b117a45c68b884651afe077c5414b37976e2efc56b9051178a469c5e487a9178e370c4db8757127a24fc2bc8581178214d47fa8b3703be2a0c24d8d7ea0a31eac5db454fa43e153a7c3cf870389370e5db87a9178e2c0c2278bbf243e2b5c5e487570c224a9430d8775115a22d479c92a70a6a2f048ba8a830f562f146e1905101da2cda953c84d018e18442f68f930b1615e436e8bc29b872b5c5e48bb70f522f1c581844f0eae18445df921f0eea22b479c8ff30dbe45c423292a5116a1f5486180c70db24964541848320a207345d48b371aa633bc19082fd08a610348738dc316d1020604081a2a54b06ac0d68a831eb22ea256bcad70f462eda940c18125014a8e1aa83a095af2b5c90dc1e7136d2b5e5df8ad722ea2f0429a861903023cfc7b18ba9035a1e7c5e38611127a24fc3d08bc524363edc5e1521b8eb6162c38385ed116a486a56bca830f4607845db4a5982ea0682527c4810dca1d7c3cb447f949e11fc2408a58949f293c2458ad6a5432b2456a848115dd35fe0c08d7e880f19bc203529f83ee07cc1df52578c9e495a94ec1b50ec612a4212529b8222441a94cc72f0f2917f625880f70f3a17f430085770b9a076a8ccc70d20093fee04681a49fc705fc0ad81a09faf41f45894be38e1a0fa48024ab1868612344558fd7083d29d65f18bec931f2ac453a48218302074a407c1e1131d0c265ac830913a5178e3ad870908860f8c1998731101e178c8cc9067115a16e47f1480f8e6210044078ffb10414a5e0f08a62a52b29dc547833315054a4e3888438a523078452b528f83c22652946cab114f129d653a8a7aa5170f8c1e589b8a4a702c407d4ab195622ae43888aae95631c243868ab080d720ec3e0806a94eb1c1c53a4c018e7a174243fc18310fd2e0e90c8c2a93a30a946d449b393a226cc4e743fd87fa30346008711170548a629080590a05414e32d92289f3f07cc0fa82fa9e6b414c6228b9b0e2230fa50dc17f143526ce38389b28ac31b9458d41d183a21582251c4a31e6936de6db90811f3e387a6dbcdb71bb60a646d651658e0e3f4c7d78f7e82e702f40b94fdd830206948b2812b1fb947e612982471b4136fe20991b690ef494c43b91f886f70dec6df436586ca399a944d28906be0dd46e052899b8e0da4731519f84de244a41ac1491d4a12341a944eb80521934288859b09d620d434c5113830245b27fac6e501ae3fd43c750f58e720f0a86dc6cf163940c60c283c29faf0e7476a84d89f07114c2468343083e)))) (q (q (ReplayFast.packedGroup 6 0x3d8a29dc53b119a23ea468c4471e5923360e588c983c2254239ac4e10b2618548a344438c12110c5a9453b91a21cd40f381bb119a14ec0f288c891a31cd446c88d10376251c7ac81e311d9234646881bb128614ec474473592ca32044b281bb12b618fc31c87350f1a1ba44a489471f92455c49f892516c2203470483d31209382600b8639129208d44068e0912091cd60dd896d128e1cd44b24e09842e382239acfc90e6a42fc7a64a4f888e2d9a4acc1b5214914ee00e80172226286407d41bb8a7625944ac853b03761ea44b489ad12be3ffc8b28fd3029a22b478a8f390d463c643d1896c837725644ad88ed03761ea44b441bb87ee13742c98021003a1dac7a2895f22d6184c3d186ff12da458c7e9872f037622b479c8a4f1e32249435181e316d2236282fcf1b0ee940de14b81c492af255c34989049fff257c38389689f133e249114f478e0e22ba4acc53b12b245a47a34f899f1241827fac1e7139d3d1e7fa895092b314ec4a88f4712b13fe626e801100421a848b5871d02d13d1e2c984df12ae25942ec8b610f3e1de44d689690d463d1c4af4b6183ca23b24acc53b12a2256c4ab8b6112da25940f288ed22e6230442a872f08da1d7c27d818123e2256429a857b1d76156449280d522f13fd60f388d8904303a44104fad91d223427a2c15322c93cae3978eba9ba71a841cb916a9af71a8483d916a91d3078c47448af8ee63ca44574d5f85e603ea1b3c3671af60d7c1b48d5e992f4544866437b9cce325c1bd9288992f399c1b892888a7714ec640c7ab12a114ee29d8b6183c223ea29dc1e512b614ec4764b538e223cb229dcb530f4a2d846508619086206b44b689590a6a183c26e89690a763cb479886ff117a45ac1a0895e96c31d7c3ad897096a706048aa4b4582ee40dc78c4b3b89ba004401086a122d61c6c0b44b338e72463a505c76114152cc638d86f4941706d479549cb8022008478a8ab102e126b6309916686cf35ec8af835d06ce374a138c27124d5252639c818b231d24ae0ee8a40924333f4687829f1a5124667f48ffe8f8b031c05e89ca8e030b7476f460780860e4c105411d823a144c00045bb8ed6117a2c0cfad03491556021820e893f126c3d48b5b12321f14490892b0dba16043038491092e126c24f85bb16ba469c3808a0702ee17741ee855492571f14490849b093e11945ae891716ad246648c849b1695247648e8b588f8b126c3e24927829a3c5a48cc49b093e2d7424d89190936248449384650f56245c5ac4927924e126c5ab49279242181c24d849f0f561ea449389ad16c22d8c2ec892b03c6282a495c4970936127c59e8731030206840b28b310c2246e2493c9210c0e126c4d587011247078c50347018c0e125c2dd849b08ca06040d081650e022cb2490c49109362d0248fc0a5216642b248dcd1b19fa0a4c68749179fb61c1c7fc486582ca0682423c1651e2d20f61c9912b2266325c0de8c888c0f126c30387c58f562d62303d17512361dac48b8491092e126c24f85e70bba05dc1ee87310aa9170e30c85c28aab18442698b4116ba1bbc8de8b531e3210fc0d6861b117a22fc73d8c810aaa21a22e1c57b09f6162c30384e50f8a21942e18847107a21548ad491d8f4a2d6a48dc49b12331ea45ad49178936245c50347b59e8a1ed248bc923030206840a689171eee2484248849b093e204c48d91750f52246448f49178f56248424884970936127c48b8b33168e2d0c59585d507a23d943d48b44922f248424b849b093e119448b8b3d16722ca40ac8f3d0f522cea48bc923122e126c493891c922f248c24d892b122e2472495c3831241248e24d8922924306047bb849f0936125c0c0892b22ea069403a891d0c76191449085031d861eac3a0492b8f5647c248ec18103423f740c081a500f640540d087a909363fd4409812509a61b64579820b0a6d2466305858b0c322464495891d129206b48814f379e6e36040cc8c989e6f06540c98cd685ef03a47e4909b212a0c8417b85fb0366173c1bc86350d0e0a4417e42f781d23f2484d832105ee0bfc0d98f369feb4a0c7ee8fa294bf09d482f827c9317340c0e08dd8901b060480a4701835a1d7c21b86288ac32c8c4c5880d14be45d42b087a516421ea4589879f164a186c2398b0b16362c5c0d691730ebe14d438088bd03ca0d0457d89ff0b5a2c722b0c7a5010645d47e4879f15e61ea4589846f16422c942b0929916362c5c7f3c8c110aa407a52fca5f16453ea6011901d1ead3e760f189fe97c71ccc3988b26901b2034351498b9646262c3d28a6316421ea4038498b96461ea458981e713152c560a8860b17c5299e11d8e46922312ac6bf480d9646244452f880d13fd297e3d48a66901b1ea48c1880c92232c8c0f28fe68deb05942d745099e660d2c87a44938e7a142492142eb88a6124c8fa86f5068622ac0dc82ea921f12c445cc0e924b116de2e585b681072c5445c8083121e2c4c0f3890f162607845318fb51349243e7ac8a63161e4142041cb151172297c3d48b0f121e244458589a5164606b4308843f03be298c3d1818101062c943518f19117a1f3c0d0814d162e3a2e05f81c4961f485c2c380892419297e45c8b1514be299e7ce8b1294bf3b1430a845f0bea022458981e1161e297c7628615242e1e8494b8b0b163a2c8c5908fa9029a) (q (ReplayFast.packedGroup 6 0x87410d867b00a231dc17a8c5484e713440988273064a0aec171821d0cf631da480c2150b8e172463986791fa2442c10e8051189a0aec62a891b024a4624480827708ab134419541158082313c10f87e5103208ec2c88597099211541f88c59032248ca020c23b0756087c3ef87eb100601040e0811488ab132422a48e58b22165c01b839102e112e601b9266822b31ac08a8c79097221f60de8c58897300dc1cb9266822b31ac10a85c70b9206f462c8115078a319c1d48c7d208a00141fb8221043619ec15d8c7709a63b9208ac5950b2e10241c483528083087c01d8c6f00661f9c3df823b0972313201dc7e70f7e0104627803b0fd220a411d8591022a21f462685250a4631cc81086791dfe31e243ec02f047612e6027929a807700ec0228c4d18b2013c08888e4822b0104627802f047631c425c803b008a313462c804f022a239225ccc71189e1fa441487e70f7e164425c8c730cf21a5c28284f08973164429284b9189a1414027887c80831fa441487e70f7e08ec2c88041127a31cc29284b9189a1414015804f033201ba49ec591008219e434b86950a0a1d148108c78843f08ec2c885ef127a087c0ff8033005e31bc627914518ea0aac6328c7b0c4124f611d82150b22171c2e486490cba195c32d8c6f18ea31e48a28c4f21fe0acc635878924ba0e2c1e28c6707521a8a1d5c2150b8e17241e38c6d07561a8a492c35706b62b64633491b806a164c2cb80a5246123be15a829b18e9239611e802b06e6065c893821e91c71fc43dc48e1852a34ca464c8c911c234341518d1c91c30ae41528e1e9193348471182a11cad21de43b82a905620a5c6d9487790ee34141498d1690ef0a641558cf88dd73b6c20385a88ad30fac1eb8a4c8833199c92e40f98c5618b43754017802e007407c437b8b8a15a4301437190ee0dc46728d6106ea36521b2c3652512399a1b2c36506f50dc643b8ce506da0dc46b242018a8a080220bc419082d21f608a806c8217099c085483d923620f46da82971b5520f6154829d1c391146383920687e70fcc22883a51789016e05281290ace016c6af43c189aa0f02400c02d21f5080601982008207009c081453b8c1a14ea3fec611149d1f8e2eb893c86ff19541bf436986d2443a311c5970c451ec68ae81ba8e9f45840dd474d816a4652370c0b524910c561748edf0c6a0c5206cc6e101b11cd62ec874e873f05dc1cf46f1894a480a373c72f22ed1a962ec874c8c73177480446238b92393a2f3c477174d0d9e341826b1f3644721a6c18121e2037a179c7650699090e0cb806e8403197482182008217015c085420d85e64402104c1e313a502160749268804b009404284d7047208dc2698601052218b431a87ab0d4d00961b38085046e44dc106849b0c0203cc14880250072082435f84d70c6a0e1c11b889904a208dc7c986a90d4e14143a185e70486188c35286391aea091c64a46a59c9a091c66846398de61a941238e490c723912352cccf199618e6329837c8c4738f41238cc2848708dc12082431079179e31c862304b2381c6b48dfd1c06382c32985e68c4732f465b8caf0c46324231ccdf51ace37b46fd86238cb2179a128c2510c461bc412d82591971188e1288cb11bde0974702425184a2188c121824519b5188e1288cc50496391a128c2410492091c666423984a208e49308241049236ea128c62304a2093412a8df68c47367c6ce825b1b4908e611c823f14cd03ce0fa81870c0244f4145801701e6039a2fec6030b9207521b3c085046e0d5c10685fd06ce1e04230460183ea002c00e80af01cd17f60fa85fd05160a4424d863d030e0d4a2fec0130016006400e887d069d0836106820b0c5a002c1484421a4d20a2c0d981d6810b134c210926905ae02bc0c380f3227a0a4431686350bfa02143d48460810b1eac102808523d517f621084d324d203dc0dd80e903ea35fc4d081e313dd179e379837c8b5f470c951453b8afa2b5a210c4d303ae17d42fd86010366108414584d705fd13f611c810d062220043f187b11d46188c93144c58316404a22ac19507e10c4e18987fd0439108e3a28aea85cb1b9c2fe41cb82e2008c0c18fb6837706ec46481cb037706ec4a388fb1e3e14ec47d8925036a1cd43a1801d002e108c17287a30922429407d8455098a23bc0f188e0898b25b42f3895f11da0f7442d445589ba45ac49f85ae85cb108c17289251f59108e172895b0a7623ec49289430b9e06d439a874322d23f2485f8f4d22b225440da87430022190c010863109221154390816b098a108c27e8e8711ca0f4447144fd88463a1c0ca8d98898b1d0c352845309fa255c6cb81bf1d310b9629d88fb036a1cd417284bd0e861eb2172c8fb1286173c0da87350c7e18e431884a92056075c37686d305ca24e426284c3099a3972262ce49098a3a024a1c8fb1ec614ec3a191f0924b23ec29d87430302250c49288fb1992250e0dd89468b5716a41cc85aa925f14dc55f4455836a426c24884dd0c7e007448285af08a6250a211c64300420d44497876108aa108a4a1c94916a6250c2d54b5388a60e44838494988a6137431f801d0b52250e14790b4927f114c26e89430b560e4449f841e928742d449fc2d709b116be26e8011004205a48fb85ae924b3c7c8f849058c2e282a474c6e508ea1e52466cf4d0b9e) (ReplayFast.packedGroup 6 0x132450b411d8206071c36f809d00a231ac01d800518c217ec2fc85c709aa31b43ce8425039a31545628c7304aa047419184ed014a07a60e08c4e823b071c2e385c9222a11fc1d283c31596120c5604103820605040f48c4d04a62bbc0f48c4d04a6050436f809d000a31842fc811d18e644bc7fe8a56823b07a46268253023907a608181410dbe02740288c6b000a31842fc85c7222242243418c7304aa2bbc3ce8ffd09aa13245284141800a31841348c73046e099c08ec677024904460cc83f08207040c36f809d00a231ac0028c610bee17142e481110aee15bc097832d0992099c62681a5033228aa088c103013a0144635800518c2044463982550cee04740a0826709922b1a0a0c255024b194401d8591024904760888c730cee0954328803b000a31842c886e5023a099c092cc4d00561fe43f488290d2a1a5c3a285050a2231e42778c6e823b09545724111813a0014630868304d24444626825315a5040e08184d518d9040e04e80510bf617e42e48465084a0754547848114d50276028800518c217ec2fc85f70b8a172416f82dd05b615dc62a8c6d03b6109404e81cd02062a3204ec00518c20b6c16e8c6d18aa07340028c610b2a17ec02885f905b610942cb8c6b18da0fe463383550456027418e85c905ba076c2e285f705be15dc0818a5514c20954477843d18e63c1c3d38aaa8207001463082df18ee0b7462a855318e20274190831d0b9217ec16d81db14ae09541298c7309ea313204ec05118d6001463082db18da12fc2fd85c905ba076c62a81cd152d01460028c610bf617e42e385c900a2049404e8103071200f46338bc302220d1c16d8c6d078610a40ed83a708d6135c88f4111824a135c04e8103007a04942c8859702d60cac2e481310349040e04e81250bde040c09a8620820700146308125013a462c62c81951f86313408184d70655040e2fd85c905ba0b6c62a81d318da041c26181cd12e60c844f1409d824a014401d8c4f005e087c6268253013a31cc3fc87e70f7e086c6398c4d0b8e17241cb8c790ea61d140818c55034a04440cc811d130a04bc638409d843e31341298c4f005e0494028803b000a31845628c55009a02740a081038332040a0a0c1e90f721eec3f0820320a6189463c87af07160e5c633814118b1087e0928051000a31840f985fb0bf217dc2c985910b2e171c2e4805704ce087c12a8c730d062b14292911d046202dc637849305b6008c63681db078600dc1c5834318b231e42cd8bbf18de313c2c88c750a8a2f6461484831545087e092800518c20144133805703e617ec2fb85930b2e086c1cb80370046087c56280b6843f31e42e38c730ea6108a10dc87d189d049601d8c65049a133410d8c4f0552045c43790fe8097319462782a9022e0934266803b21fe1f843ff831105761f9c3df87e5103200bc0028c61189a066409283f100d21a0c1d2804b0469086e63284cd049a16442e285c9043631340d281990236087455f82ab18ea451410f8c6f18e614b428889e8843b31340158c65049a00ec0fc827d043e31d488282ab0fce08743df804b00d1087e0028c610d0600ac01d8591228a197c637865d04061f943f388190f7e0fd400087431959087612681f903fa1f943f088190ffe0fc418883a50576297a10dcc65099a093401d800518c207cc48d8c55021a086c55f826b18e6194443781fe843731940028c6103e6246c62a810d00ae13341268051007607e42c882ab18ea451463780330cba080c3f287e110321ffc10d868304d608c415d8318843731942668c73043608740c8918b07ea0e5c3a28c78843b00d42e28095011e04cc294421b8436087404580ce843b00d42f7900f0266188210dc087019d08062828511204631ba036c04d021201b2092cc7318ca313c0fc827d2259047e2888ae080a3014462c819500a2462c08f412198e6171c63c87530e8a2b4208fc03b142101462c8816d0b92165c0b88037034900ee1ab836d06e60dd41ad8c6b18b231e4633803b18e6095408a8c4f0b2e3bbc4728c6f00a2313208ac03d24cd01460208c75007631cc28882b7040101063c48418807716543a84005842a0eac002835706da0d6c492862318d6102463340058476164410f87e70f7e001432e86570cb619446378c7518f231cc8a28525189e3134017804f022201b40348505032e169c62c4005843e1f9c3df83ab047600ec63780330082313c00283a918ce07dc08a891b189a013c090805105c213541954051843e1f9c3df803b18de00cc0208c4f000a0ea463381f7022a246c626804f00a2046c63241158476087c01d8c6f006631541678c77075600141d48c670b2a0e942cb8355081231ac264811518ca0a9c16184fc822b172417184d50f360d8a028c23b220d00160208c4f043e00ec63780330fce1efc3ef88030fd60eac11d821503f20454635890105ea0014626804f2216086c33d8c77023e31541618c6509a20cac080813500a1047e6268c6f0242047c22a8c64823f31342fd830104ea047c7bd85670dde402c08d899c823f313463785c518e214ac287811f133d0486080812900a301b42878c70800b0bd41398c65000a0b0c090812518a9001610e821b0c4e0014028833f18aa319c0fb891a8243171c2e482c3058a315463b8053123642b42b3918918e2048446542f58576))) (q (q (ReplayFast.packedGroup 6 0x3b9c1328357070e31640d18c61078a319c01481970fe2013c1d487b9102e27d4034830d07e1016e047805b18d610ec0028c5b013a047401f85910b2e172403781a502d501be047800518b601bc04e912b04c6040a047c00518b601bc04e8c6907320474635803b18ca43440848c75055e042a02dc11f000a316c037809d073231e41c68c670de631a42fc85fb084e0d5c01d8c6503e2171c2e485ef024244ac13288b1189a31841d4833d175a1ecc3c587ef00b6023c63b4121846e31ac01d8c65000a316c037809d18d2131c1cc8c79071a319c379811d007e0d5c2c8859718e619343a287130f6e206c77e411f98d6113c08e800518b631ac037809d073231e43b68c7521a231a42fc85fb071a109c63385910b8e17245848707161a1d4c13288b118c20ea457f409d813a3162085c03b18ca001462d912b157e096c639410398e63184634800518b6171c2e48399071a31e43a98c67078a1d141d48b0480df001462d85910b2e1724037811f0b22165c01c817080df31ac2cb85950bf217ec081842706a20e94212848d076e3184085806f189d042e01d8c6518d2131c120800518b607c48588c75055e042c138891b18e6315433c82c30625042e0028c5b007e00ec6328c69098e16442cb8c4d020e05bc62c819706de2832083c5c90349040e2ca859706a6040c0838c4f000a316c2e385c9078a0494626803904c6082a083cc6718d6001462d85c70b9200fc0908c69078a0d640f482650421040e2ca859706a6319c63581070b2a165c1a98c670282313c6348121189a001462d803f0076319412c81030422042a081cc6b00763194090800518b642c463a82af03d2099463083a9020507a6626800518b631cc0258b89038716442e280470a59048601d8c6518d6001462d90b118ea0abc01f81f104e2246c6398c55020e31a4263825b0242098c630867905860ea4189412180763194639825b000a316c8d88120828304946268c6b097201ba092c06318d6001462d806f0b22165c2e4811f808604460d2816e821731cc031800518b617143f68c6f0a5a1444566410786b231a2081c35915e901be0e18c588077001462d806f20f6316401d8f93237e040a01dc03b189a001462d806f20f63164014823704c209bc6308c6918e6013c33c810718de144412187b90fd608841d283a91dba319a083c04f000a316c83d8c590052164476c8ecd0a0a0d5c1c7824311c6319a037c03b000a316c2c885c718f2041c084823704c209bc6308c6918e61d4c3268745008e31cc33c8c4d009e001462d85c518de14b401685110d32220c44387eb0f7e088403783cf07522e2c1c68c668213001462d804318f231342e285c71132083c6378c690cca31cc3a9852d0e8a097c08f410798d200ec6268c590052001462d85910b92065c0d18107046e09841378c6118e6013c33c864d0e8a13ac6378ed90a0a2ef2083c03b189a065c0028c5b0b222264637859b147100ee634800518b609b42fd85f90b8e17bc01d840718f22f04864912b0c0e18ac335838d18e61d4c635878b18ea319c21387450eda2bc45f68b23049210bc1fc8c61181a31b402b9111092a08ca081cc4f038631aa01dcc5918d2001462d803904da16442e38bc1225622643378c7318de31e43a9859b0e8a2ba41248c61231600ea07ec67924c502760df8c6a811f0b1428c405b8cfa040a002c00518d1014609b862080971644100403b8b26165c0f98057004617ec2fb8fc3011e04ac05b40338e221c2458f402b95fa1c1c57c4005800a318401d805118d600ac63284c7054e093402d80330fca1f8440c87ff013a0c4415d80fd18aa0b1c6368b13157e0d9c626804b03320872081c5950b26197c82440fd8d0631ac63284c71df63b7c1d2826b07e20664626409d98ca07cc04e8c550236045c626891b189d027608081050212043c6278c4d18e200d402b826b224100ce0158c65049a014463582a7007607f40ff80330cae31d202dc02b18ca093401d805118d60a9c639865103fe1f843ff84c7000a31840f9805b189a027448d8c55021a0c6a04ec051023900ce2c88033005e31bc8a28c4e80b700ac632824d00a231ac15381f900c609f455f402b8076001463081f30b2a164c07e8c770d0e042c626802b04a6044425e805b0d72191c324865f0cce080c6398c790fca1d1440c819907e9016e08884bd000a318407e8c7702163134129802b013a0144635803b11de07f43f2881900b609a4081912e80b701440028c6101fa31dc0858c4d0056094c0888c6b11de00ec0fe811d0fca2254413881918ea12f42ca859718e6016c637810718f21d143b6836907e6319a08ec1e918d5041e2c884f680b7001463080fd18ee042c626802b0076094c0288c6b11de07f43f3883918ea1444325837f189e31c402d8c55009a041c892411180a231ac264800518c203f463b810b189a1a1c0f985950b2617142e381110d72191c32f86670cd231cc63c875318de14b43a2851117e904460288c6b11de2c4a081c3a5022103f604e800518c217dc2e286df0206071c08e814104362b143808c730cea095410f856f01fa04ac092421f825e0cb210dc141023a040c36f809d00a231ac0028c610bee171462a8577043e31cc3419111189a094c10d421f8b8a17dc36f857718aa050408e8103013a014463582550437) (ReplayFast.packedGroup 6 0x1b745f4874f035d134631991fb043506be51f8c49183e259c40f85d90d46460c9418aed156a1a4c0d744cd9892307c6168c370e5e1d7c40f84fb0a6a1a8c2ab86e516b62da4264c1dd1569131e85e92370435131624884d886f701742e2860306f6494a25cc4c5097100ce83e8abe805700cc01544c5888e10c45bb44c3847e37fa25fc771052a2afa25ccb71087e2e12152ccf31b220a946b84221844238b4490829d1b9d124e21190c488ff16447f48ef688e31bdc3a042c3a22a422409c40fd85863ba407e446b8012004c06844559c6a0b246a5443d8ec2109a219c02d0d350a566db8433087a0a541578db2887b36f41518da8886736dc84082b51c4d04ee09d84331a360abc694443385720ab4724413b9c8234941588e78815f02bc09d442f8152149a00dc01b2275109630c91fe852f2324212842f052e2382217c4251c660ab468b4425855e0ac414c8d108847006400680d086df0dbc6ad4419858637a2203c5910a9d0fe6007801f02e10dd60ac8df31d7249321aac37506a90fd6054913c87e74074073435586aa36d21d5cb6905ee03a43ae4223844613121d3c1e3136906560f189ae83270e9c0c98195197d0e9e64981991add09be43b826e874b06b40e440b3851649a405981d283931d7c13f84810392416a1c7c47d091229c21c3c387052e0a946bc438799e20a6467a426f84de0e1c15b89d0870f33ec14f8d0c86fb0df4595847d16510df6240848716c90dd68a78dab0532373a1b7c3530532358a1b6d2670c050da6344867f04710d9e00590c686c719bc827435d9c863a041558dc8807300e41054359853e35e21aad14d1c390d4e6b98d6d055635621a8cd751b0a0a646b74349963a2c2c59283478d4611f448b433f824a497c845433d8d0644447e7431395922bbc18984870d450c960c288ab0686491a189cac915de4a842458312841b1cf40c583c7175208340ec431b82ca069a18cc0f91dc21bbc07c884086273c7c52b43119ce63754188837506e63a3c7688d8a862339cc6ea835b1cd10c360d68d5c8617061c0c581d9098a1cfc76f405b8eee016c56142f586921bf2171c2e304a609646dd42e39c8e093c6e642e187a23d92167cf6f1bbd0b1e01e90e11dda09ca162c56f0ae21b7c06a8eb10f2d02b62fd92771d5202b409c42a980120c8c1028a5e854f06040cf42738ec610a2138c30b159109be43b8dbd1c460a74690426da182082a134cee30789099e220843116e906e614786e1051a06e430142639a8609246a042439b4a386415b8d0a845708ac1218daf054a3402121c2b7053e344a115cd371bc60a7471c422192420a9415b8daa843f3aa4784421d87be0c1c267421ba2d6228476942138c56448a108c5e90bd617842a542038e3e3d2a100cab303ba28f20ffca3903ba2ab20fec1df130507e60ee8ab283d329dc0ee8a10838711e475741a383c626320cbc1e3132d05be2388fd282ab14d44118eae828305640a88a28824b002c3604121a34a478208fc18124fa3f2a001c6bd000504761f481550e1a362208cc6630cc216a208bc3cf179504560f08ab282273dcc0cf411183ca2792087c611035a3e1c7e9410d83c22ad2085c81d10550426043831f04f9040e1e584330666398a04eca5d22862c42047c76b0ac101be174926880b72b2c2448a48809711bc2398b5c80831abc2a286d080770e9c351403184ee08e455f40298a1a2b72013c263222100160028c5b004e44ac0028c5b00b6009c0208c79009600a46378c73007631942c885c718d21d4c12d8745006201bc1c98c590b36273c5748087032a28ea018c00518b6016c0208c7918e631a43a2803b18ca171c3a98031189e00a4637866b18ea0ac42a28b1880df001462d80270072084a020c5950b2219bc1ca8040809700c4627803b022e3192020c7810e5100c60028c5b004e00ec63281f112363154020810d006101060028c5b004e00e402d8bb718f200a46378c730b22171c08a8c5918d21d4c2cd83770e8a2e5a018c00518b6009c01c805b176e31e4639802918de193c2c8835707260e1c6348c5918ce1d142cd80310de6273c1be81330a1a31c2014cc73000a316c013803900b600ec63281f10b22171c2e48ed90ce2148c63880411236413c1078bb718aa0e1c131808b18f21d4c0878028808316440028c5b1db2009c2918c710ce231cc01c805b007631942e385c9189e0464766820f176e0e1c131808b18f21d4c014cc6918ce0f146308745075226e2013cc69189a016c0028c5b0b9201bc62c81a3032e009c63980290082313c01f81c300962edc507837718f101060028c5b0b22011c01d8c65189a044c014802718e6001462d805b00de31640cb85c9034609642e28c6f0a5a20042888545141e31d41bb804118f100a60138c73189a001462d805b00de31640cb85c9034616442e3839518f21d4c3a28a3b0b36011c6374027989a001462d805b00de31640cb85c9034600ec63282590b2200a4627802704ca27b4047839518f2166c44c8c6e811f00144898c5a80df16442cb85c900860e4c088402798c2013c013803b18ca044c12c805b032e01a43dc806f011e319c1ae87f0811f16542cb85c70b920d4c3b3835080df00ec632825900b6001462d8357070e1fc46334029800a316c3328c4d0076319412c805b0b8e172401f91330426)) (q (ReplayFast.packedGroup 6 0x164476985a9043601143168633021209dc0af8ab123ce0a1405686030a723aa442f4285892e037a0afced304ee057c08486dd0b0a1e8c3099217043618ac31686e90c6618bc2d480450f5601dc355874f0f5216443a083790ee21a8c5718aef15da2b9456f8757221a2b2407082fb02720bfc3a684171e0509f64f581dd14a509de3099217043648dc317862d0b523b4c02280dd027e1b742c287a303d31ea42c8833f0ed22bec7a78537082209ba084c6dd0b0a1e8c3099217043618ac31686330c5e16a4769804500ee03743a787a90f5643dc04a851d1d86004c00a87410a7221e485b85911562479c869407781ba184c3d1874f0dba16143d592170b220c8c8f68109024207a41428ed3043601140af862b0c5a18bc08c827d026601dc13b8ab1209621e43d486d9051a09bc7824277864609dc93881f90fea06cc84d428582421c7c27991d483d3485c309810902421eac19191ed01ba1e8c3a786dd0b0a1ea42c886a122d6059c38c839723aa1364099812d0db214dc591808303d20a143fa8959093e1a8c8de8b25162e443458d428583f22ee413b41e990f23c120d7c3bb077a3b8a090cedb0b55042690b86130f560c8c06e86dd0b0a1ea42c884ef09ea476c0908109242e184c09f83230f561ea427784f523da03743d1874f10f207a2084d2170c260c8c3d587a909de13d48ed80dd0f461b742c28591021209dc0d781f9028a05a20fccee30d121d020d7c61309ea476c2c8862f0c7a086c0b1d02f067d042636e92170c260c8c3d587a909de13d48ed80dd0b0a1644084412184fa042676d84cd024103763d487ab242e48442778109242e184c908826d0dba1e8c3a787ab0f52134494184ef027e16142bc8b9f171a2e445678b9d173629dc5c4853509f61a4c3ab85d901ba2cb419082e3248104fe30987a30f521eac90b8357098e06bc27781631842311c617813f15de0f9c34991c91d0904fe09f92170f561ea41ab84ef02130c8c8c19015010e04240c1827d04f64954090413f835e184c3d18163185e18343d58c470e121b742c28c39242e308427d85d90f520d5c277857914820fa40fc8aef064613d48ed814d05fa170414288ad116a22cc42787cb109a1cd40cd8511027d0a163d181630f56311c0d78709050a30ba17ec7a302c61eac62381af0e1229046178639113a3ca4142d1b3164907e62ec86930e92019c28d88a282c707e41428163245d0a1690b861306ae07e43d5844b0dba15e42c28c35183a13ec0d787570f461d3c3d484d125062acc06e8b59021209b4277832115d608e46158535098e16448ed815d03960384009830b21ee47cc77184950e5a43e42ab86df05fa0a14230430b9f9e04e435180a9079a0d545904109a42e1eac3d484ef02123b6c6bd41f98f56184c22592170f520d5c2778a3d06160f3c1f286a315d60c8c27a91db24be3d0c0fc430b8f56184c90b844b183a30ac36e8585186a06bc3ab87a906ae13bc26887a30e9e1134100830b064613d406f849f092e443435144f5a1824002185c6130f56112c61592170f520d5c27781af098e2bac1858e791cee1b3c7c5430ba42e184c13687ab0f5213bc26887a30e9e164426b84d304721f4c8ee8f1f0615112e0d792170dba161422584f5182e176427b8ff7146d13de8c182e10d4513d60d792170dba1e8c3a787ab0f520d5c268844b09ea1834397875709de15e429a85190b6a17642ab86df0dca13dc27e4519835e485c225851909f60b8435191831fee28c228cd2170dba1eac3d48357035e112c27a85350c1a0c8c39787090eae13bc2bc85570dbe1b9427b8fc5209a119444e8f2920761dca27bc32307d20f443519183140e1254823812d1f7113d660885d91eca0fa41e88a3323061a8a225c1af242e1eac3d4835709a21e8c3a786dd0b0a13d422584f71821112e90b86dd0b0a1e8c3a787ab0f520d5c26881af09ea112c27b8c16889706bc30692170dba16143d1874f0f561ea41ab84d109ea14d422584fd8e121d5c30d844d1eca3fdc78785b1146222d42f6928303562a7a225c4fd035e183490b86dd0b0a1e8c3a787ab0f520d5c26884f50e5e1c243ab85d90d263f147b488af08ca1b94215844b09b20c8457944fda42e1b742c287a30e9e1eac3d4835709a206bc27a8adf09ef17647b244f58e5e1c243ab857907d20f9c1e88ae315ca27bc56f86a30a6a4a0c0c28fcf1f6e13ec52b8137025a155c06e90630dbe2b2456a849520e913be30990350232086a276c7570e6605ec2448f2f117a22fc7948f530ede1dd48ce90a681bb122c06e8b02835f1ea43d581af188913ae55e81dd148d13368b5863d0df20cfa136d0c10dd646c47a541af8c26485c3d487a30dba15e42c281af17d21eac1ab84d10e9e312460f8c2d186e1cbc27d8535099a2ad40ee8a3f09d61b7c3728b5b0642123c276855901aa0bf4142856109de1aac576826d0d2607ec0e68de089df405480b817f02c6072a276c7a90f46312490b8c1f185a1cbc0d78be9099a2ad40ee8a3f0356214442987cf10e61a945769017029a49342b044eb8a6a13ec2ec872f0c36407c2ab88530bca21cc43486a502ea405457644cd8f5230b436e8585186e14d490b8c1f09f61e8c6248f1f1f9225643518b5b01aa1b94243855e835f1e8c36e85850af21ea490b84cd0c260fdc76287a90f46) (ReplayFast.packedGroup 6 0xfca172c4b105ca03dc2e781d8859b35341668e1e885312a40da8428874307dc007801f03e205ac1d043e587960f9220bc467082d10b6258826c882f11bc5a043e587a62b3a1dec431088e2fa21ddc4bd088212e21dcc5fb03a50e460f2834b83ce260a1a4c1fd13c90c960f089e4861707844b942878862111c51140f5a07e03d4011424388d211d45f240bf80b202fc5ff824316ae0a1c1858ff5187e2ffc621872f16ae45d46138c3306f223a44608855203e306c76286150f590c2e61f8bff1fea06047b18be10f3e3104234895f12ba0bcc35185e310262e52179c4af1e82402c5d492591d8a17ec2b68778850f2ffc0f08aac848730fc02c8bff017e0a1c5568a1917c2090c6219173117e21cc7fa818116d203a440686a303a62b9c2fa901b1d8a306a121c05917fe02fc143824315590a1e02c92448487243c7fa41ff939e2da455741b78ace27e205fc05917fe079451c40598f521eac05f87a3036e31040ff80591eb2309c30790db155a310c5ca84ed0d4506de0db89cf00b207fc7ac8242836f02fc3d181ff00b23d6461381b709aa0c8419186d9187e310486d8aad18861a8c5738b3507b63a020dbcc3f1882114c26c8465184e183c86d8c43163a3f6c3ab844f20bd032e90a813c817f309c0ff805905fa1c944e58f151f9e00dc0b8834b036e499c0c2848d077e1a2414389cf017e0d9c0658f590db20e440ef8d3f131e2aba143c48d077e3f3c78a82fd0e4a0bcc94f923d23064214355911123421b6430386731d7a0a1c32342cf859e22f202cc7a917c207fc1858c27188210fc4af895d00b21a8c3d18c43035a0604307881f1e322e5445e88130f9e06844e7814d1d150c5603d922486171ea41928aad17c231043c691bd184e1eac620843f0c1e30fc8d688bd1e52436c3ba41ff861628e418a81ff0f5606d484d87a30e9e45d42488b6b0b9a3c7c3d48c27188225746218b570d4630fc3ab80df07ba121c2ee83491eea01fc346909086f3310c1bc8c328723436c62040ff891603fa18ac7a906290de63728b56862b28e43d5831486931a8c6198c1b221a2d5a18ac31518820d2419243558f9a41a435143498f462f846138c3f0d463c6445e8f2923560d22192c7a318850c560ff87a3184e125c7a081e3139e45d45b48ec51882310c5f08757187e30cc5ab8c1b0e5e0c4e2408eba82e710fc30881ad02e63bc2185c9cf03c628e217ecf8308a6123419242e3892e1362142c49f24b109f624b929f00b109de126849e8217119c2168333099e042c200427194fe3284409426d830e40740ec4263972a25744af881282734a0409c424d8e660722121c1df155907a63208022835f022481c418f860a09c20b1c4a101b904fe332866f0ea5042622084471731039e2bb81ba81bb06146be8508812b123c87c407781ee06ea02ccfcf10f200dc78a400da42e184c03b800d00670484136400da42e1eac03b86ab01ba04fc3d1874f0dba16143d4800d064213540978137026a135c36c803300b207cc0738f0500be02545768ae315de2b945758adf06262b243ab8f2a80bf017c0568dd90572340a056c2b5056e34c204ac6ab0d5a0254056825504ae0ad466b40ad815a350c0e68dc8815b097c65381cd191d025664d825f04aa32aa042c6cf1705017e69c8de505663a5a02cd2170f5601dc00686dd026e04d426b805f242e1eac3d487a3027e01dc00683210dba04dc09a84d700661b6409784d50e9e325c0fa80e700b22b3c36e800d026a135c30987a90db2325c90b87ab027e01dc19081370066476c2c880850722086c316828d083a06e2042d2170f5601dc00684d50dba04bc09b81350f521b643d1874f027e0c8426b8033192e07d407380590d560374359827d010a33a4741819913dd021603b800d09aa1e8c3a786dd025e1eac3d4813f064204dc09a84d70066039c90b86ad01ba242a02cc6ab00b21ab4042825504ae08fc658408584c607346538dc880b3090c865915280671b6436e85850c26485c2c8800b00b2017c64b874d05160a3c76086030c5a18f420d821b00661c8a02fc6ab157e3e2c865898a80b3002436c859123ba20141188c970d122bec1dc803382ce0e6a006d2170f56184c03b87a9006622347f48139001a1aac36c831504de2afc7c582e3199a336c1268ca8801b184c019888d1fd204e405692170f5601dc355813f0dba16143d187a90b221dc402b84d30db200c4137874d001a114c2068058801b003400586c7010a434a02cc3bf0211015e36c892e8067485c8ed80ad0f5601dc35580dd0f461ea436e803300be04cc87b809500ae0164761847123be472c1cb85370061017e3d486d90b22485c3d587a30dba161406e807723b600cc05687a9027e042438c839709b2017c355816280bf47740fc849b00be063a0b1c031097e3d6c29b415f8e9a105a084c6ab0b2240cc8ef83790ee22b3a019d21723b602b406e86130dba16143d487ab0b22042401991c502c500ce0848033242e476c05687ab00ee1aac36e85850f5216441cb84d9092a12340d786d9006212fc89a85368067485c8ed80ad0f5601dc35580dd0f521b742c88133012a004c02b88890e761c8c1c88397077e08e40198495091a0a2a084c6dd0b0a1e8c309862d015a1c7c333862f242e476c06e813f03d102b630987a30e9e1b742c287a9242e))))) (q (q (q (ReplayFast.packedGroup 6 0x1302290c57b1fdd090e121855887730604309907f0dba211c2c88739166629fc78a8fcf1d8605741dc85211dc648a493f83c48acf06045998a7f1221074e39c818b09560f2438d81d302ce3b4a2acc46d167d14ae30888d08a531c6c2bf44b9a1d61d4a1ddc287108e0eea251c71b1152046444741e98dca3f9c3c940eb83023cfc0da876101d649f430181e90a7111de53f8ca11f6d074e0c5873903a5112e35d86d481cb079425c405180a2079c4e981e100a22acc295805108ee03942af917517ce2d64615856f186903962b3847701ca0d5c0f3852b00a2112c2cc84a30a36236c46e89bd103e24444dc451b8e9e156223bc1e700a2274c072852b00a2159c29484770a3605640f08ab322ea311430a8ec518562d6461a8dc3183914a62b38a190947014408a40e583c2079c0f2852b00a203944d88937126a29e4509852922ea128c5c9456f835a1d7c1e544a3965e1b945c781810342053445d8fb5171503960f380510ade274c028852b0b26157c2c686150ace18840f0844b1d8a2acc3a784bd101a2bac27b86ab01ca3f3c409813703e607c411c40e5901a12cc92d818701ca04b40979115094607c442b459383ce01444e981e100a22acc2c686150ace18842c2805110422da40d48c2b00a230d4295861b00a2182c2c5853517ce3f7c351458d80a2112c2bbc4bd0f5915be2b3805103c22acc028814b03ce06d44e9896324fa128a23bc4651e1a11da2b3c1e500a228f22afc47508da2d0a2acc1810a520fe40d0454f8296444c0da80e52282128a29fc0e5094503860dd80e08947060479f91750376128a295c0510896311a294c18101d21c0a284c6192049128e7b9802302c20a9a23bc47508ee29b21e9c1ab035a2a421dec3bd175e11a459e43bd88de119c5a343b9830240fc07a83b9004501463d2805081d703ac889432d8a120f12114c81f0d45074e25583c3078e0d14114858c82ab060c03a81a480a3014425181e70896014419681550a9614fc236851b072246f425e88d511b226bc4d581e11fc626540c08f171afe3ecc01b84b30e7214ac45e8793139a40fc07a8023110a074a0aac44b065a0ef402881550a7e152c0f3846d0a36235446c89af03c22654294891113421a8c1e98f31118a20c440884ce8a97079c4eb453f83ce26ea295cfcf030a1ce42368f6f1e52377c43a83310dfe09ae1e2875304d60cf21dcc3b910fd14a60c09227034a3f8c03c8fa8865b014419684a383ce2752221c1e113310cb60aa80510896079c4eb832d135e110c0f086a31e3e2652196d28f0296236446a89d7097a128c50c911303023c5c35189ab1f6605340b08f3101ea22f44e686ef0d3a1b9429489c7011a268419683d3060e392a294d0ed139114262e880618d12018210bc1e5147d05560288390821b290406ec1e313ad0146225859901ba085c028815504d204320aac10d0c16162c25e91750062312430d8be9173a30b461b86a3035a11b43af815484e306047d981a100f60fe47ee80df250612cc0748fa280a3085c06e844b0c1616642c5844703c209c430d875700a2061478a8f77029a09a454781ad154a2a7c876885910c63c8443687d7116614ac0e2405184e214a43ab874f097a45d428481ad08da146c01886a3172214fc5c64031830245d43a788131f6618ec0f9864100621ba492d81d31f3e17d40284509928a1a8c409844316e509c60f0859904e22adc134d17504d109c60f08beb035a182c55b874f12d61a8c409846725262e7a134c1810e7209c478a8f331f6a165c0a48268842f037410b81e5147e07840f28757143e06b423689e5146645d42848a370d4614fe21288bd1e6114ae29f87fc8a1345d45b48a37140e28cc1e5c79305a3109445e42178896079452040dd8896182c2cc81e10a12085c39c8f1f030a3c548c180dd1eee053423284a1156a111c55b851b14ee2a7c1a185d3078a131c19e8fba842f14240f082d10796312455a874f097a45d492d880d0dde445401886a315da2d6c61b8b9d042e1b9422084631c251496789821c87970b440f08fc915690b4628481e107960b44292452983c21496351851d954a3cc445e8f2922fa1ff2168c7570e9e12f48ba8fc924b63c3440680d5222a1194018851b159e2e443518b2d042e1b943c9830705a1146e223860b0e22492c3ed4031901a204c7da8fb30c6618ec0f881f50c8204ac8c286d30d5209bc01843cb8a12078428d8ab7088e1d3c30584bd24b63c34406911508ca14743518aef16ba2e7c1e5821702b21c4410e882b105a3dac34e8b368a3b20344098fb51f6618cc31d81f1120e04ac35482388a3707847e48ab68a1307840f285090a333c7c4f2450983c2079451f8447148227948ba8fc90a12146435189ef140e3cc41e98f508a331d5c30586a3140e28cc51b88d1221a1bfc51885871df2022c2db450988ea11cc50244c7a0e61682225c7a1098e112c08a84fda292061439e9189095e35fa27bcb59060e2baa225c79f09ee1e8427e844b164231145ac8be7035a209461544fd898e1e84664811489ef131c3d084f70229111622284470ac113de48781e713a513d627d857b1e49112e2258bab08de2d0a040c161010113362cc876b0e2246ba263c7a1097f079451e44b983ce2612245c69d21d911c60c58f78889711a42338b3885cb12c417281870376) (q (ReplayFast.packedGroup 6 0x75e3af81d682f305e494642f785e61592106c4af0419067e24d819e85eb1d8c21442878eca0bd2138c60b0fc5036e016837e80631d0c0184021804248fa06cc0db01b109a6306854c84cf182475541d788fa18a20cfcb6905ed05e63a1898e80e7175c42e402f80a212f40cf81d700e205e4039802f156901ce13380730ad100be3518179033e00bc0eb4179833e12f4028817903af067c05d81e70dba184c028880f03c226644c884670bc607944c6830b1f32059438f922b0d41067e30980510e86067c4d6818120fe075c90b8f3f110205940ae84d10395075e0f389d5033e211c05d81e70d4601444dd84670bc626ba0cfc051033e0f5c351419f83ca28fc25e80510e860e443d680bb0d46079436e85850376485c0288743143e28c447581ad08ce067c0eb84b113de1aac3498e7e833f287c2338a33140e20944ff40498092162205dc0bb05fe061436e859100a21d0c25e87ad0de247d43bc8685245206920bcc071022102ee0f38051097a02ec1eb83ed02f2203c03882670ad201cc4f041798e8612f4309859104e102ee02884bd01760a1c0bc8071156905e60f3844281771a8c17f8309050e00be02887312402485c308844703c21b742bc86130e862a945548a9f0c3213ec2ec802f00e63e640b292910d5a1bfc41b819f1f5622bc0ba88a50bca219a017c05103c22a7c2ec88f511f21cc4223861104d229dc44e88a3114a1c243e788071e52210c85087730d9a1b2c2f585e50eb2219c0ba817902fa06840a68385038a00bc2a280bb24421452184c1e7050e4a3a17fc28703c20442143c6130b2201443a184bd04e306dc3d6426994ee2a7c2ec923484cf0f5c1f18a6e822b18447878fd31525040e08c91ee81cb0bec0af82fe811b3b346bd405180a200c405f808d0dba07843098031156603940c08f9902ca067c38f84f30d41039601884be811b0794046803104ce03943cf8115049e1e7c36e86130b221d8450581b50c0628f47868a190302444c83f80b103a214e431a863d0e8217441bd92291f9a03aa072c031173600c41348115011a079413381030c26060483f89ad01ca485c79f84d11f6d040e25e845d1486288450986fb020509a625e80310f5a07843098591036e2aca133c08d0d450396018808d03ce4a2c07281e1132e060446d89b911ba12f44ec87ad199210b44de83090afd098e1c4838b1da5093e6238be7103e2e6a0ffc6e51fce23a20dbc1b50ad502360188051011a06dc0f381e103fd06de309808d006204540c584ab16d2079c0729179030e41fc46d88dd203904560188114811b00c402880bf0c2618840f0808d006212f4127818b0f5a1cf48058ba9095e3b0c0d981d9048606da127c0311565090e257818b1d8a2ea42b681d8811b00c402880bf0062023425f421d9d8a40f2046c031022a16b430a879f0062311c3108f1f00622f9c0188f1f0abe079c133821d035a1d7c1218b9b011a133c4158f390f2216f461a8c2b0c1e1422046c18507be0694575808d23061622121c58513a50876184918309ed074e0c28189895609b209cc5350a41044e0c08f3f022503be329911b11261c52073c181204d012e26f84e101cd00c60f081e703ca0144025803101de04e44ca87a10f4a12f4900921700ae1a8c5548a9f156a2adc552911714d5015e90b92010c261e8436e85910f4a1ce40c28fcf230615bc761832d026604dc01983c7245212dc1b4840900ad04e607781e103ce26543d281e101de1e8408486a3156a147455b4109a40212e436e8739030a3c547e7856f1d860f1c1e29229094218dc8f240ef8f4212e40f381e501de04244d789d702720ee411489ba827312e44d784410c261e844eb89ab08ea1e944ea88d511b2060483f86dd1e3e444c3518f310a56231437f88311da608740ae89a101ea3fec2c4410983ca03bc3d084b903ce28642b386a3135e275c40f89ba81df06043d086dd097a3cfc23b80ef1eaa496a077c1811e7e11dc4068613242e00cc83f91db0f421d3c25c86dd0f4a12f47e480e9104222e41dd845d013206a423286a307ca03bc0848b9d0217207c5f44109a42e184c0c0907f23b6053436e86111e6214ac45e88c50dfe1f3c418821b038a133c31980b9060204e2077c3e512d631245f58aef173e4a048de8333021633541278dc0806301440f08aad00a2079c4e781e503c2012c3d284bd04d21e848ba8031021203bc3778379031211742598e8d04860ef20c4c0ef00a21e9425e81e7139e07940f0804b04d21e840188109101a3c3423282630d4631046218ae716ae149479840ef80a2079c4e781e503c2012c3d0874f0f4a12f413480311f9209c2025ca3913ca1e94025828701de06244c187a10f4a45d490b8a41143e28fc5038a37146628c43ad846d03d106263d08b3b0f4a12f45b48f5d0956074c4bf898912ea11744bd846d07be39ca077c7a500961e8452086a3143e28fc798875b117a28cc79489b713fd012e3d087a51e3e03bc5038a410d46012c4c18a3f22ea485c3ab8a37146607a451840ef9e3e184c3d08b3b0f4a3f2425391811f8e231c4c3897d1312061c0c480ef0c22234429486ff216d15fe0d6875b0215075e07484b1063e075c2fa87d28adf184c2c88ec524023b8a0c6c18d044a0f122acd18314ad0c36308830c89731c6c0b28b31034e3ef425c44c1896a) (ReplayFast.packedGroup 6 0x234c46b868f10f61fdc0d08281029a40da0fcc3d70d460796255929f00ed06ce0f380e7015a0144397876b137626ac21881ad03921582073c0ad0162185431091131eaa079c0588a191e3e018c02886a3135e26ac1eb80ad08ae28643b584bd0ac2111419583051c8102c60f281e7016202b430a89831d8a28c2072c4e304e102c6028839103ca02c48ba802f006202fc50f8a37035a1d7c8b988bd084a28ca058c72f1f9245d451b8a0703fe28ca02ec0ad01ca02c402e8051015a1e7c617802f0062039c05f418f8ec2115c2a741399fda3c7415340e78f3e1d3c30a86210b0a15e4762896b184230e4406928109f62bbc15386931ec102c605880ac81cb02b43cf854a80ef496403b8d7e8177175438384c6815b02b43c68138815b078405d80ad006212f4072818f156a243c3d640e5817602b4031818f01ce0bcc056818f156a02ec7da80bb01ca02b40288be908621a8c5ad8c1f07ae105c4068aed060e20bc80d418f83ce02b44ea40e7957a25bc4b88813174903960f080bb015a039450c8ab481cb018c05680bb01ca3c7c55e8db914f5039605d80ad03ce018c25e80e519922ad2072c9dd157a25bc5d280e724b502ee10b80ad83c2014407281e700c602ec09c80ad03f208340d9818e841b1cf425681850792452448841f9888e01440fc890f0d460f5c133917d154907e60288995199207e435140ad817603940f2805103ce02b44c18b6913c9075e1029204815b260c4f28fc9015902ee02880e5027202ec0eb820d05ee063e0c78a8e841b03940f381390176075c0f2820d13ca087639e818b20163f042fd82430ba1083639e844703ca0144383897312f225fc0c584af08d20c3419883c283af01440eb820d0d461cc41eb82ff151d0836028860b0d461c1c39883d7124e40120fcc73107ae0bfc4dd41d783ca02b402840bb827203940f281e700c602ec28c8cc9036736e453b40bb888e079402887070c1606cc66481d70d461cc41eb80bb200a053480b8a57060e29aa05dc7070baa02ec2378a6a83af01440f28447036633244ca41b38e0e17543518ff1017611bc503418fa50a45920c4c1870a7d02ee1eb80ba827300c42bb40e7829614fa05dc82f0e9502b650f86a30e620f5c17f406383c2018c02883e3005e00c43978033017d018e05d8615015a079c02883e3005e00c43cf8621017e018c2c380330e1a30848d38c2f0e56460c57740bb81ce00c401780bb097a0d5c22e872500a211041f18e7c81cf00c4028802f015a02ec1f1844101ce02fc2ea860b02b237cc405869d0662227455b8ab5246a1a8c2528f1081cf014405683e319923c7c07281591892469c83640e5805e00c405f40bb86ae3cd2056c0ad016307940d940ad80a200bc01880bf02b21c341f18357013f05b48d740338c1605648cc402f83c200bc04f803303ce16b453b89af126624c4073403383c202c4309809f1d8a1d1c0f38051015a0f8c2208033097a26ec4ca88d511b206b40eb917308da060435188c520ca20c44d084cf060e062418740b183ce0144056872f07c6110404f80b1035a075c8b9846d0d4622fc46288731062133c05d8a9f132a1a942ac40bb813e184c0c2907f23b6057418086dd00a202b439783e301ca16244e388d511b240fc2ec86a5004641344d080790dfe089405d40e5805e027c3b58b692306063c2b040b18dba079c019809f151e251c4dd8945250502b60f0802f00ba079c04f802f0f3e1b74031896d12d64a0a031c79f13ad01763cf8ab6806701740178761013e16b43b586130b22014401881e103ce1b743cf8a77132a15e42c28ab708820f8c7628aa90e5e2a7c55284fb04f229ac031877f0f0202c48c1821d00661aac3568e971bb2158410f80ac816302c43514063805e01740f086dd0af21e7c55b81e7132a1614554809f154a014439786131d8a2a7c27d827914d6183c2ec85ad14ee0f8c47d88f70ec21dac2c880310b523d2c271804502ba158410f80c71d6e3c8c42480630e6a252c35640b188e6176427d85910dfe1c5c3a5889b114e213c37388310272407c0ba84cf01aa1b7c0fc830101c901760178761013e184c2c88031120a06040da8f1f1e1a444c664907f0c061b740e880b10a72164431a86410c7a1d042e8805d245248e204fc1e5064a23ac106802f0a8e059c0a686130e3a16a47fc80510f3e2904397834b020245d47628a37208228c451980df0af613ec29a90190c1e119413c8a1f140e10c40d6875f22e62da42ab88bd117e231435187cf1ede21cc41883d7038a100c80d809f099d08360f28613041a3b141a5420d83ca0c94508834b0dba15e410680510e5e45d45198a31146e13ec13c8a071f922da41148a1e84f323a4372884a841b00bc0d9c79f148102ee30985a904363b6c3318278805f014401884bd005e02ec0d987ad041a01c4179c2f31569083601884bd0f5a06cc309802f030a41fc4d680bb03ce237c22180fb830a0bdc257826c817700bc0f38051006212f40f080bb07c60fac0d98f5f0f5a13f44c69183149502ee0f08447005e02ec0f38613006212f40d98f5f08ba03ec9478ec5230613bc3568e768367078408880fb805e184c2c88031097a062c07d87ad0486300207dc02f03161b742c88031097a1eb480584af0e7a2ea40d981d90ba2158c02e80fb243a083217fc6091f11))) (q (q (ReplayFast.packedGroup 6 0x20c01585d304861f6c26388ad029a3ce478a8f6d15e90c165cd87570e5e02ec2ea8707029a22bc80b926486030034828800283d703143d58a11018a2c8c50086110eae1c243b988b510c237cc02c800d12ed073e623916517d5050e62386a3234e02b2062c02f018a2e02084c02f1701031601780c502321eb40888c09030a04240ef802f13822ffc7bb87db0ba62fca084c1c700ae036601781df1381015e0848056818b00bc06c81191812077c3518611035605ec7b684890e6622f445f88c111861f3c7948f5310aa1f7412181cf0e220ddc382870f06be050c0e283b503d6031206cc11901b2122435140d9805e30240ef86a30c2206ac0bd8f6d0e6622f445f88c111861f3c7948f5310aa1f7412190bb075e073c388836b0e0a1c3c19a81c5018b00bc4e08bff129e480490b8bf717fa2fcc06280d9203d000e047800285ff2f445f98bf717fa2d243af831285f300bc58942f7805e0452179cbfd0dca2d2210dc6dd043618b48e342e1805e1e9460342d1817e089460342a7805e078c4e241f9805e078c4c941a383220fa41ea416f83c62702001c00302de1eac0fc82a714f229ec53e8611034601640a980ba834700340d142a783f20a9c55c8abd044a016400681e313310a9e0a881f903221844153805902da1c940bc85d7098e047455d42a783f200340cb82239fee078c4cd41f983f2088c5ce428182a6184493680bb239a3e52114c00d0329088e30881f904463c7c0f1822900b2054c140828581762e6a140cba322ca2de2114c00d1345088e0fc82230c22078c11480590bae054c79a84c6845300344d7422397462dbc93683dd1f2a016400683a683f307e40f18c490446016462282258e5e2c52111c00d13a9042e08586a283ff1d5c0ff41f983c6020c2ed822504463c7c0fc42259fee1f6c4d3800d00b1088e59389a9160e00345f1822483f306440fc822280e71d5c7fb807300b200344e9422380b205b43928073023a07fe3ad8bee83f300344eb416f800600bc54b802f170200bc0b78c0902321d5c03981e9805e2ffa0b7c16f03cf00bc604416f823205bc0f18613005e079c76289c083cf1d5c01789c117ee2fcc8ba8f1f16d22ff45e88b49090207a20e9c02f138105be08c875703c600bc0d986a313822fdc8ba92171f922ff45f9910d169104560f189c28007023c00140f5893609b206bc6e50afa035c84f409d8f520464017894d12a204540d94077805e48240198b80800700bc589809d0f562c8c07a8a63005e2c4c04185051432008424d84610006061c18e834f1f161aac03b89091cd503d60178b131402280c4ef89f30936020c0c385d90b7e0b8455f89f51e3e05ba04ec02f16262bcc3d58b2303a6079c07a8a6514b629a404e81e081eb00bc58980831646008407a80590ba607e43ed8afd06fa245c57b41f9805e2c4c01081f9160d03d657d802f162600840c091f1164603d41148b0d042e2bfa07ac02f16262c1c07a81fe83cf28044fb8a0303ce27ca0e9c02f1626074c7ac8a6283a7280450189df13e6078478f848713e905be24d8222822b12ac0c08f4120fe074a087c60b0b16045445688b510c20f847bf85a315220f4c3ad810f10da14f4553400380060a040b78a6f14e229ec1c78f19117a3dbc94a8dde82df1a8c40f8a8e80070aec1408a93157a2a2447e88ff14fa2aec0d6875b0666014430883d10e621c2445688b320ce05bc7b5881d066e20242d985b90b6210141c083b10d6a194411f867900050a0615d8285093603dc17c807684f31c443868c4a84cf126c84780f70bfd090e3088f0e844b02b402c4021830a125c13e8b33135a008210fc02f152d085e40f870901ce121c5a0420d8d4607e65cf81f903ff1eac12741f983021d0c39880ad23e2016462480f58302184c83f83d10e6218443848beb035a1d6c0289067087222b42d985b108ca11e44369259030e2d44494853501ea2d520f3c48103c31c2407341b3805e2e04017822917a106c626a8e40823300bc6054111805e28aa073c6111ee102c60178b7f170e2eec60280ad87a200ca031c5d50d2613942bd883e80bb046435340518c223e12017c1e1005d00c6305860f184d00be02e80b1015a185401780510062018c05f8a8f035a1d7c8b988bd03622a9431084252125018e088805d0162014439780ad0c2a018c0178031017e29dc47d88f70baa115c0d88ec5153e2a9431084e50af2161455484fb03fe29ac4f886a307ae06cc80b8f1d01cd06ce54f8a570d5a3b1c80d41b180ba02c40f3899482230174058811081cf111473a40b1816206cc3c680ad0e9e45d430a8ec501ce00bc01880bf0c4201440fc81b117ae305c60881ad0ebe0b448b941f987d63ecc9418087120506c605881b30f1a02b43a791750c2a3b14073802f006202fc30580510baa162c310857903f222e4406882108ca06a40d8820d0ebe45cc7ba88bd24321a4c2128ae4841b25145ef8bdb15aa40b408941f980a21cbc30d880d03f206b43af917308da3dd445e92190d2621ac29a8ae483f32f7c5ed81ff168106ce073802f006202b405880bf0c1601442ea858b0302186c30a81b3057607e40f388d9137623544888431035a1d7c8b9846d0d463dd445e88bf118a1f3c7b7886b10e620c420084030d6e028c82684cf06761c2c10689c722fe273421289c8841b) (ReplayFast.packedGroup 6 0x3bd426c41098232051408481b2828b00bc09cc1dd152d042608c802f016645d47e48045813a1b6417986ef1d35006600c804501b31ea40844045800a011400c846300b2054c30585d708c21eac0ee80d91e3e05e453d84c714f9036602c815301b22e74305828481b32e941408ba2808b118c00c82290009006600c87a9008a006400280d9027105060ee8178827301642eb819102da118478f87ab0e4a04740ee8abb0fb62ae206cc4611e3e0362087c7ab03ba065a075d237089503663d580ea808b006400280030f56011408780590f52175c0c8816d02a21c9408e80d90fb64262087c7a9008a03ae00680eb03ba078c4cc8ff7132d03ae00680eb13b6077c55d40eb8322077411184ea808b01143d480590bae06440b6815108c21c942488959023a03643ed8bcb03c60f3c4ec8d8301d2121c5af40d98602133462540458322184c00687a9011a118426b8959214642dc8e28f01008a24641374045836a134c3098591082206e42fe908f0e990066002804508c61e9406c845b1e3e00bc00c80bf044a042a00cc0eb08c6185422d876103221e0485b8ed30032051c2038ec50435042e0ee8a9881d701dc78f845a81b3116c0178f1f03ba2a72022c003000a118c3d280eb008a00bc60384630f0a1e040c881a30c2a116c3b08225017e164404680d881d7068c022802f181e02c4046859108c6185422d876103221e043c280d99e9616a485b8125028e101c63182210d92471c36e404588c61e9401781a3054e0364168808d08b6118c3b080cf107a103c20386e10b221854206840b1d5a06443c08f4b0b5242dc022814500ee16440ed80f7067d03660d1802f022a089405f846308b6033c195808d0c2a06443c087851e9642dc110814505ae102c7c6807781b207e2021c0390416010c0d3402b890e3f62010c85910c63ce43eb90970f2100160158003000a1ea401080770f5603aa07fcf1b136d03d63518c2d183e30dc5ad817b0e66174c07f40eb81d6042c02c803101ea2c3c1828b9c8217003407ac1df135d03ae0d580eb00b2042c58780f5185a0dd4622410b80b2056401881df13a602ec4ea40eb83be00340d589d3139227540f080c7021e122486192850d4501de3d58a1100ee00340fe4057a1720d92010c7a900ae03ac01087ab14ee3d642308b9d0e4a1b6479a906f1719008609c8ab51eb20084085413981d601640ac860b01761eac5598f590042093c35140f582b2182c3ed80bb0ba63072075c613001a023406786d901ea03ac53b40f583023d6483f84610a6e325c26a80f281d71b643d589ad01ea003406786dd0af2023430880eb154a031c367810f0422341492683731a5103ae30987ab030241fc07540f5956a3d6413e810a81d706047ac827d0d46207c1278217128a03d202bc0570f5603aa097ca3f0d9e28ca075ca1100ef01643058159147e02ec51e40578f561b640068981019e279451f8a3d14661b3c69984611e3e466c69440058056000c00281eb005e118c3d686d9013a015c03b810908c602cc017812f01d6300c5fd8159018e36442498d3281d700c40d587570eea13b445a87d501d504be8c18fcf1e2a3ccc73c80390292376c1ad8e6c81d700bc5da8bb102b2493203bc02f141a05b40a08d9080af00bc0e384630166027436c8c8300ee48040848057181206ac01786110eae1dd427688ad176614245d840778356118c36c802f013a02346ed8a0d145e289c063810f249a0dcc73c40058006001408887a500ee00bc54b8463005e04bc3a786d9013a04e406380eb1a6504e60178bf6825f118c059c02f019e02cc36c8d33013b30243678bf680ef1e940178a9708c60234309818120fe01dc406874f1e7e1b640688c970a6e07d419382d5069901de0c084630db2033c0598c970a6e34cc0fa832b05aa24e413640338db23642002c02f152e000c0158111013a1eb405f86150c4200bc002874f0b0e161428d813905e61bbc0198e9302ba05646c983f9250500ce0c08f3f0c2a188422d877d222606d40d0812f025208347538043238e0db2002c0bf005e301c3978005005e2e0403b803320ca483a002c0cf016600140178139022634ba0aecb7d09ca2dea089cbf309ca2fda002c6150c42116c3be87851e1a2864889840b0656044c0e8800518a20a6462940b3805e02ca089c02f08b61e147868a192226102c274832b05e6247c69e8d2305323462075c01b0846124c08940b3817a031c4df409d805e1644309808d0f5a0c1c3a79201242e2a5c0c0809d1e7e41fc17986ef01a222040ae80eb08b602cc6ee8d35053a38d2183c02f152e033c3d6808d0c260274195820d04d314dc83e92371dad083622d87851e1a102c137409d943202720a1c6bb0dad00ae001802b02321eac5cf87a9028601640d5815904f230bc1ba90c318961f5c45b91b2828700340ef89d6821f1b3c134402b973e000c08c87ab005604641068059060e1ea40878abd18962fc40108383179d043e3d4827902b2043c0108142860f291451281ad06ea28d2106c02b0232290455b87a908c2184c4d6818104fa41fc106849b030e09b41a781f123f60d92106c7a9041900ae08c8a411eb22ada001c00303ba00aa180c3e9079e2f32015c00300561ea40f5c7a5005e03160ef8c0700e22702015c003018a2c940f587ab00060c0402c860b1646)) (q (ReplayFast.packedGroup 6 0x114c22c8a3f17d215847d98fcf034e1b641c98a8706b9046e006805904521d0c08d8a4102a63d14058808d018e2f72024c28b09a61e8c024826d08b2078c4ea426d88b2275422c8a3f1f6607f60ef8ab48093114c22c842b009203743978f9500b2184c36e81e311b223544d289bb03ba0e944ca89ab030e3fa486086d902b208820c3c18707e5012622980491482046e7e781a7029a059402c916520da1cc45d7404988a610ac39782b103fa279450f898311da23ac4ff83a5140e216c02c86130dba046c23e86a3031645e413680f70091046e6e2811b19b1099e36f82668563069c0a6816504b20162145c02f05160ac43d582b78f4a3022158c1170516116462242ab95162a02153c1e305190a9606381a7054a05348a542a597f2069c0a6816502c202fc91690ed17e90a2e145876b005e0a746038c2b09a6114c3d18be70db22c8462384830d9e3a0214ec02f0f561e845fb8c0b03ba0a340ef89c11f9e12e40d386a317fe05340b08f6d245a22f42458bf285171dac01782911f660a341458293180e30ac26984d70db22c84367816b1fc90a4e8ba802f0f561e845fb8c0b0eae09e435187330b763f241798b1301fe1e3a13cd17517fa2fdc78f8b6903162f4410b8279035a12041e58bfe85232acc3d58a96851b28ac3d58a3c8517082401787ab02dd0a1678f845e85031cc47df42798e72164430984a30e361b7428f888e84c31b9451b42598baa1c1c30484c6849f054c058422f8c1247f2030c5cd00c108a630487070baa3e5a112c5d50285076e16981db1dad088e3438f2705e23baa082c6bf020a46da0dcc48d092a0a32082c7610371010632a82c905620414020888b062d086e55a81dd147d064e0c982cc832f065c72a8e4104be331a0edc62b0c5a076c1184217805e2d220d9c1b30595084612282411ced01163678044841b00bc56d420b84163d9c6ff420b841608f48fc8dc68417329411d8cd6840b371c11e8dfe83f33764652825f1b8d07ae117822d0c56002410741e1845a08bc009913e83b7004c14741b38366352c15e8d4683670afc20c41a39c2a38342cd8d6a832f065c66f82591ced065e12e825b19ad064e22a82c1057e3552036c51100d9024e029809280db00b4327806d1f4a4422096c66b1781024e0968092824b19a480140f38ba6170a061c60d16cd01be03780c2804b03cc2108125004a0ba400482050c6a45e411940bb8eae02ec1e98193038a1f5c45b8195936e30aa0c9c0c7185505e60a98387032505ae0068453072605ac18a925901e63fac137416b830e05ac72c800b07560a2c137416d95660d1c547415d872a0e4c7a541598842049436280f304ce01220a3c98503be279a037c18708b2114c012806f084204948bc863d0b5d050e39787571e8d04963008290823b18048ec4119805e183c3088bfa822f00bc6034115981a01c454d41099e321a8a061c36f06a60a4c1ac40b380e2278a058c60b1efe218c79087d7116607142f591fc811b2c448b28b2680ef05342b08611164a01ce05d8b2080bb3c6423e82ce809f1a84309927a800700cc06c803300320014001804f00b9015e0b4925f23a5013e0c886150f521e94027816d024a02cc02b8f4f00ed015e0c8816d00ae04d436e4057805e015c60383e91a49015e0c8816d011a00bc0638bf907d201ca027c7a50f5218540a8802f009e35dc02b80bf022a364415582b1053235849288d71007e0d8c0548eb32321015e0468ed31ac21dfc1558d90809f1e943d4810102a200bc02b80bf0162494402780c70efe36543868bf8816304c479b404fa4a2065c15280c3018e3b348cf90c91daa36346c78c991ad614447c8804f049643f202bc08d00ae31ec36e405d800a00cc00c805d000501de14b853720ee1d84363405d82a2064401787a90f4a01740b680bf00ee02c46bb81091b2204563bf8d950e1a301a084c2ab05620a646b0925122de35c2058c7a9065e0cac0c887a500ba02fc0b68151005e02c43bf8d950e1a0452058c2bb032205b40a88d9101623b348cf8261219236346c78d6b10663262058c19102da05446c880bf1ac20a7c6b882d705ee45e411280b080bb1ea40a88191011a033c02b80b300ee017429b40b38b2218543bf9237216e051c0a1405d8f52023406787a500ba068c69280739b8e0adc73c405d8f520cac0468c9705ae45e202bced30efe065a019c003000a00640c880570f5600cc006816d00b21c940a98f351b2900ce019819480af00bc0198b80808b031c699403383220544039804502da00cc3d580590e4a42746ca82790e1a078c4d981dd02f2125c78f8b691b1629d42408b5e808b01cc0c88613011a00cc02b819102a2023436c800d019e065c0928537192e1eac02286130b2240cc8e28291051e0c741e0805d0836107402f86030a7245fc0ee86ac808b00340468613092e062c78f81870d1642dc36c80cf238a0a4464b403382a206440178045013a1b640198f4f1a66031c0ee8a94808b01cc017811901662da48ba804480e705440c8807302da04243d580590e4a047484e81171b0104260c8807302da05440178033813a00ca039c19102121eac006815902ba07740f180731331065e6b08d91056e33ca0aec0cf06021f1469241598f561bec006808d02b21b640678537192e13543008365238a0a420acc6fb0922) (ReplayFast.packedGroup 6 0x1ccc3ab8bff17e62fdc45e88bf0b16174c435842510d214cc5fe84f90b0a0b1203fc019023501ee3d0811680ef042404f4035830200d2039c7cf124e071202ac92722c9013e39c81631e2a06141a1839704d500d639c8567078a3bcc447402196da008200cc7a30856006422987a90f46135c2698005085601dc02a800d00b200d46248beb237a45941178f45029a22cc5208f1510e6021c35191a720c20f6c5774035801a01643d1874f0f561ea4397803517d2259c2b083a516b6013c51f81dd00e62ad2027c967185a021c03d808910262bb435584f1183e2ad4272869309063a7a01ac72f001a01643a791bd009e1c1c12c822f050a02ec0a98915116a037c5198a1f074a218401a807f0756481c5a540558f46134c02a89d712d625b40ef81e3156e35fc52040558f52134c02a89d512ce25a40ef8ab51afe02ca02ac07708a61eac3d184d7000a10ac027808d00b2184c36e815d00aa148c6e94055911a164404b8091201e0154081408da37a1cbc2cc8259045e0a140a98915115a22d45198983143e3ce4426853b074a3fcc51b8267140d013e02780590e0e0964073814d0119034e0f18a408167078c51f408d9e2e3c54351848902d901de22987ab0f521e8c25e842b188e31145f38b2103fe18440d68077001a01642c58c2b136e22b445a8f390a121f5478c8c3521861a8c8ba814d1e2a09b203bc7ab12c6259426984bd13a6077c1488d7f054d01ce06f807d033d013e30981650406013a037c61b168901260878a2a804b41e45154021942a0f4450e400580921e94010802f1812001401080250092051421587a10526000a024c025032200840028049005e01bc3cf807300ee3c7c0da84a9119a42ac04686e307a9023658986d905de0274336838904e501de03b81dd024501de58986d9013a19b41c4810b00e20fbc1ee88f311e22a545288a81018e403439e91f5094a0634163814280e70014010802500de1e7c22f406f809200bc21587ad00061e1c22b8ec5027245d46038c0b07ba1cbc3518b6905fd0096010802f01ba009401087a5005e30243d0842b00061d0c14e821e804b008401780dd0042001401780250f3e045405984630c2210ac589822915322fe40d582a4804b0084002802f08561eb4001876b0f0a1df43c384570ac202cc7e7920b034e06940db839302c217240c18ef7096a034a010c0050856134c26b87a30f521eac00680030e9e0164229860b004206440a980770176037c36c8025164601cc0464025801a01640a9845302d601bc012803f02f102ee31986450e420e8203bc021032210ac3d1800308a6001400680590f5200bc136828509910086002800d00b2182c2c5842b0f46000c22987ab0f5200848ba8fb3146e28f451f8a41143e1c1c8de8243035a22b42848a32804310ac3d1800308a6001400680590f561ea401780771f9e008203bc7a90f46051a010c6a30856000c3058453161e069c0a680770176311455a8be9185a312460f9083004102ee30580bb039d008623d80c7004243b20a3c26d050a28fa0a1c199191903767d98a2a800b001401789c1000a03740178fb30441048e54c83e914e5043e60383e91701034e069822a81bb0014017811a800b1e8c0878453000a1ea43d184d709a60124215814702460fbc1ee80dd0ac231244b3896917d21a8c576872f035a07245ad81d7030d0376024814702460f741f780050f46134c3518f4303520374229842b0e5e078c4d289bb13423d140e480591356098c44f4123800a3ecc3d18a41000a3ecc3d48a3f028e1cbc22980051f661ea426b84d3009210ac50f88eb11da27fc4c183a5017a281c0c381230c261b7436c8158824706b43ab86110c3601648e0858b23fa245c0a188ad116a11f43468f3910da1f0c3518ff322f2411c06a80f713de28dc12f825b0aa2048a0accfe9218205641374147800a3ecc3d5802f04120a32002c7a3000a043e2158002800b07f42298263000a1e8c2698049021e10ac1a483ef07ba1a8c06e872f03ba298c5478a57074a227c535410f8f56043c0a3400583fa1e8c2158191063600120fec7a3005e10ac02c81fd08a6000a0fec7a90f4607f4136821b050b46f414287071efa29044f28a1f0e5e418a136c7ab147a077414841fd8f52069c0a6826d03fa2752136c7a3237a09b47bf82859f5e08ba136c7ab0522077c4e940b3816628b20dbc1b717aa2eea075c59101d506de2f382aa8213184c2c88071036e2a5a024c049021210ac00c879f08c5027e1fe809e823709b44e04109809210ac3d1800281930bbc855404982360124145802f085630243c3879f08ae302c5e88b130e5e0e9410b80c9045228ac0ee8a971d8a2da45f986a3021205dc23e906b117e1a348f48f53063e3e9a064c049005e046c60484570f0e1df43c28b1313820324110c1e31455032690581a7034a05841c985c90306032411080d39d9e034c89e42299f6601c454b411b8452012414587430ed61eb4017811b017e184c2c8876b00e22a5c0db845e823708a4024828b005e1dac038811b152e3e5414287310d4509b60ef8a9684530124145802f02de00bc08dc74314563f3c0d3831b0d46053484380be80930a2c26984d70f460124215845908a6046c624800d00b2158422c87430452054c0ee8ab5001a114c22c86d902d601bc01283508453)))) (q (q (ReplayFast.packedGroup 6 0x1432180470e42004400e80171d420a3c74e8e3b054234fc06687a30e9d013602580471ffe2592025c02f0f522542023c7ab005e2542016c0170c7e0074041853700960a3a014c297002d00060b280050002011c7284001800a013472b81011c820e6472d838d1c7e06440008069005204cc873802c805335340c88e5300d61504663912b0112021c0148e5480d300140268e571c820e6472d838d046e04e4899862b1caa065c3a282490266022403a8df11ca608cc2a0850d111e304a000c1011cca04a46638e5301b6143c41c883b110e1f045e480011caa08dc899404d807a3fac0028165228a39441cc8e5b071a38fc01e80d121ce029c0028c7f009a395c36c90e90f061aea026c101032200b4895813301123954729850d0a823042016ce411a9a331c016804d011e44cc13282371be206cc03483a9239d023e6638e411caa065c3a28432803700140678017007a03440548295073205940238e511cb619641c68e3f0de6387c72b86b102b6006c86a80a7023e026c7f58191245a03fc3d4843d0f4a1e7c30a86210266023c7e784c081ff0014067803d02ca005c06880a9052a48b41cc80471ca2396c32c838d1c7e1bcc70f8e570d62029c04d8feb032200bc04e87ab0f46023c729813d0a8244ac0438b831ca9023e26d80051c82387c6a6810118fe0d5c30f85850266331c016808f046e0562047c04d03da01a43dc87bd0fe62f1c43888190cea0fc475f833903260a0a041cc97002d00ce11d8e0e802f00bc58987ab002e023c591822902de2bea00bcb21002e03fc04186a3005e2c4c3d18b25005e00cc2b08b13021e298c7ac8b0a821f12240ae40838d4600cc2b087070106177c4ff40838066020c2b0889d0d3a11447be89fa81ff00cc2cc85610e0e184421f91651fa6053445a89150066020c2b0886108a21d6c78b8a591602158401987070baa21842ce80830b161cc4457850710ce18745314017802e2c84585856100663d148b2814d1e2a27fa00bc02f1626048c24688ab000a142c1a182eb022a3e3c2b0876b05fa13645588ed5021e0854006801701fe0ca210ad1c321b20a3a091c02f1f062c4a084c1090246163c0a682150d1a41640cd4033844e00cc00682f880672694867803304531e8c17c40339f3a06042b0876b005e2c4c7ac8865006610fc0b78af6844f00bc02c8b1284430abc14c8e311c6e1d14714421f9a9e35443a28d56830b1cf40c28a7f079212bc017895311e2086e0ef8071119d0866017894c841333fc6ed85431bad081667c8d0f04aa3452101c49702d507fe44c85aa83fb19943ec404b85b20b5c02540ed8af63aec37285c10ab9038607680e0833f3b142f8819e83af05340d48f3d17d5073e4958ab68397098450341c983920f9c1e68a84839329bc1ed8a78837f1e8c01941bb800a131204cc36501320dc203cc0791f6106de1028cd6836312142448b62806b078c01a41a9887e01fc019419f8b0e27f418c9028831b287c0a986a3210e2fa20c4c4370005061e769805882fb15c42b985011e1505ee397906c8283054c305872f028240120bcc7fb090e20547ec416f889a00ca00bc0170f6105b69328b9a82bb1c1c0ae416b800a47420b1c321091e02ea0aecf3d037e039a0acc6ab032d055e273859e829f053c0ab415183ee07c4089410b830206240ec40158936061a004c009002a042a0a3c1f70c6607c432287210225032625480c8828b00bc227843b17a5032646680c92539050e00283a2827300143da409182fa0242091c3dd050101b612e806c8237134c0d84115800a3d22089c0050739043e002839a8217072c0b44109800a0e7a081c33d225d03fe002822681ef0a1c34f875281bb03dc0dd901c818b06b421d81c88177001426c40b3800a0b8a03ec07d055102b60c2815b068a43ba04fc1f703ea0bd44a04097a0ae3f4a048c73107b608641d9408d8e620f74836407f829a05948b2805880ef01dc4ca407b8e6202b203bc1df00e707744c1404f83c628ca024c7a9016500d60ef89e480331b3c5524005805e006401a80490e8610ac604879f0006302c22b872f17a22c4c0d6875f0392085c0028a2b03ba2a5c02780bf0a8e05345fb90c30f9a3ce478c86a316d205ba027c72f0b16182c0a98bf721861f343e88f390a123c843c78bfd04e21b7c07b85750225001600c8035009230243cf8c0b0e5e10ac001845717a206b458981c9042e1e1c4a8894d000a16b45ff860b009e2a5c48886210d464a0478c89c1117a02f4039404f8e860312024c2e1181100d601a87430ed600643d6807b145601fc0278049170205440f180771381013e00c804f006a01ec03f8bf70ed61d0c3d68763145611c401286a316261b64398809d018e3e5405f861308fe34a203fc0190b7501ee00c876b006a1d0c3d6804f199211745e8884700aa2ffa01ac42b003201ec001804f022e302c3ab80351456078c4e091750b7609e47e48bf717fa1a8c10b8b13090e03fc3c94035803201ec605811712a2253421580030c22013c3b580051e2e35fc1c4839708ca00d43518fd9117a3ca45b3809d1625013e0278019152e1d0c00c80c4809f0064215807b0006013c00c8138809f001400c807f011a1dac00c80051456045c25c804f08bd023609c807b0c222a5c51581170d46302c30e81ab09720224244817b1eda) (q (ReplayFast.packedGroup 6 0x69c0068492801f00cc0078019002e018c020800b8032069c002923d21523ddc361800b011d018e11b80171132339c75a852d008100ce11b8b0f0d55003e00c8005004e00cc00c8027064208dc00b8043001e0a6c15a806304a6326c79d8e2a80c733ac79d8cc0801f0044007802709aa00640d3803d01be08dc02181271b9a37846a281cd1f9e0722019c237002e010c02f806305420acc6d88ca91b9a076c1238da48033009c095808902620014190823709aa006409680330db2084c3d39111002e01a403f82b300e901fe11b801700fe09246a08cf71b46073415086ad1b363d6408e407f838233f203ac255047e3422034c06904aa130a034cda10492371a019c12d0065018e11b8d311a06349c14d823b040a076c6854033846e1b6410987a70f063c1c888803300c6340c693823b1a1500ce73b80331bb1018e00b82a1056636c462f81048033009c26a812b011204dc0988005064208dc00b87ab0f521e8c006862122f61aac02c85f10c0a01a402f8bc101f215cc03a8019046e1aac0318d51039a3a2203acd3903823a5a034c089046e1eac01384d5026e04ac8bd8131002e1ab40348b8300ea031c69b4075970607340638cee80d300443d5800d0f52009c09b808900d2051c11b84d5025645ec35686210bea17c43d18131000a0c8400b808500ea34b405b81b11ee602b435140758f5608dc01384d5026e04ac8bd80890d5a1ea403486210be200347f680590f4604c40028321002e05f403a82fd226e007c21d8b8312c209541044075810a03d46244069846e005c05a816c808308dc224816c804f08dc00b800509b201a444c8043062a083c316866b0cca009c128808900ea0104049842f015e01fc0668e2105463952066c017019a0a8c6f882490235033670e82491bcd01fe724807f1cbd02be0578241042209141578e84815f02bc70c825b1c0d02be15782991bd1024e05780288083094411b8017097a04cc049802902760bb4066825b0482342c70b8d491c32010470d40cd819a09246f88df90572341a066ce5f1caa0ae468f407f849237e203ac01100fe01a411b8043062a083c332802704a219ac0f8800509b2005c3d587a3102612ec03a861f02661614014813b0826057c35183db15060c0c5ac4075802208dc034804311320c54107866f0dea001426c87a300fe07c440984bb00b21994013825102963dcc317862b0f561d043d4808900ea005c31085ef0be217cc30280cd0342033c2e680e300c7113c6228c1f185a018c61b40cd802207c4776814b071a067421385d100d605f4281407f80d208dc0218315041e19940138251011219ac316800509b2005c2468499037203e401491850f561ea478a809903262d645a0807f16b50266227843b17d1009e034823700860c54107862b0132009c7e781ea81330014034823700860c5410784d90c5612540aa823280d3001426c801700d2033429b80a90a4e18b431a80a9046e055404c8239035e3c240d3409985ce08c2034c6d9000a13643bf8069091e125406d809901b1036e00284d900d21254247877f211a050a034c0050f061dfc3bd87a709b2036c06c8315022605446df8011000a136411b801720fa286c7bb86ab04720edc03440db8efe13641ab836506e2423441a40cf899608440d140c1802e113c00140af815e149a005c37106ae0d94752800b0f5246ea04dc01d002d002e00b835701320dc402b8365007a020c209800b0b9e026c815801d86ae007205ac357089206fa02bc35706e20d940a4805702d1026e04d8016813f0ad415c8cfc8137020c872853680af015c8b5801106ae003c1b883650292060c1b3802280af00441ab800f06e20d940a4818300460264752876500ae026c2d280110b92180c50d80b50105026e1b8835706ca3a94340809b2375015e008800f082a3bb40c1805681370d5c04c837106ca3a9430b908d1d65018609a81310a6222640938135026231746e58d430a5e160c030889705b60b7c5b48dc91ba207342a98aa880c30184297401980322ad200fd19317b5003e017801f0136003c46780c10136001449681f70f3e1e844aa895323f611343848e6f03be0614478893b0666027a060c09b119e078c473400f803e026c496879f001e485c3d084d0803f026c017892d000a07d40fb801f11e2000c226843712aa25040da843c803f026c017801f0436254a00fc09b005e24b43d2816f12a9003e00281f1003e003c0fb817101820d82066c295002d030632286330e521e94393409b800a026c26a801703ea07c48f182948137026c0fa81f7083e251204dc08f002e07d40f881f7086a026c0608dc1053e478c1fd40c18136023c00b843503ea07dc20f81f107fe0c4204dc08f002e10d40fa81f103ee38946d6835b1c51023e0178b81002e1ea40df844f173901ae00881f520b901a6116846b058500261919017010e00240268a5f046a18ac8da4013a02e0c8c002800d092600a2004c01100260022026c27b247609d2025c0170006113c21d87a916ed011e06086cf0db2033c699402d830205840d040118096004200ec4490005004631f86310db6435400884dd000a35ec0164011805e012c4b4804d000a190c023863100961c84008863f0da600744a880171d423a743d1874f24f234fc01682ad041e0c74730401d92a218c4025863f0da6) (ReplayFast.packedGroup 6 0x28fc51b812f140e113c3728e9a801f1b640a9800f15da2d6c6228c2d186e0fbc06386e51a5639646c3400f889e096461a8b5918561b943678e9a8017002c5208c49188e3e04007401980120c8c00687ab033e45d400081cf00121ea400687ab064645d402c8001002e24341008019153e077451840198c161a4c00c8a3f089e089200cc15307de05ec2644013988a1a4c60f4009801a01640028001002e13643d587a908ca002430580130032113c00587570d463f6445e8f291e1e08bc7658a3d02f2077424f8ab28033004c3d487ab0002002c009800509b21ea43d58001002e2bb451f8c4507de07743978ab50376127c062818c8027001426c84650f521eac0008013002d002600284d90f521eac00680590002002400b801d0182012c50a8ba1174a124424680210281002600284d908ca1ea43d5800d00b2000400b800900274684059848d0032006c2648a431412004c511401b8036287c48b8a3c8037113c0a981dd04b22aca00cc4eb1482311c007cf4517d500263d487ab001a01640008009001729043518c49188e054c0464009801a016400284d908ca1ea43d58001002e1a8c004844f0eae3f6445e8f29045e0652004ca3f188a175c00481dd117e2ad47ea81bb17d100260bb8f530f8e21cc1ee81088003002c1918009000a1364000800f0f46021c00c400fa306002a000c011001640540bf87a90db2405c0068b0f1e3a01e40438323001e005c004800509b21274232810724ea012c018831501c2252c011813d07ea02ac053861f052a180c000875505f60994014801f0132009c00d40298172053400b843b035a006c0e287cd103a100c14c80279d363a5c6a98ce100da3a42009c72f018900263d4801302c600440058087034a05fc03c8fcf20220c8c93a9017001201f452f8005040e3bb4011838d20f61cdc07b8289084d004e0088f590016021c0839017029a0c8c93a8017000a2c3c00687a32306136404a8079202a1b6402c8465001201f452f817502fe3bb41c68023019615e42c2861f02be00a421380b91fd61d54377860b0026009c8418033154230945a68c19182a06ac1e54033985a03cc27290ed0a9230f2013cab916be30ec6188c4b184606ac0764013889e064c0588b58801f002c8c1800b010e0c8c1ab92750012001400587a9010e0c8c80b8357009a136417386d90025002e3d4800d00161e8c00b80bb000a055436c87ab016a003c0608b9c801f0c540a3800e80333ecc25d400b88ca002c00b87ab001a1e8c02c8aed089e2bac38380e715dd003e008800b06420c8c007800d00b2006409a8131034e056c01180a70152047c7e786210f5613543d190b500b62bac0eb8aec80330c8c005801715da113c0228ae2801f003c0988040801f0c8c02180170032069c044800d1e2a06843d5800e80330c8419180430106002c006836702e20a3c0a4862d0c7a1ca41b28ace8003001400c84d900020bb48704019807e0c8419181350262083c8cb862b0c5a034407186ec8003001426c879b0032000437782f10f562c3c0fe802680331eac00284d90f362c3c0fe80190dde0bc4013c0270c5644c4043827a804f1ba43169131010e3b2200cc005002e00fc2c2862101a217cc2fa80e301961734043803903420e34213809880031b64002801709b2002c25e8101003217342e584ff0ada465c0d09015007244a4895907b00762bac000862d0442087c1118e9701fa384200cc03f0b0a038c068400f8d561c9402f805702d9002e00b8019001605540d3802706423f3c11b822d034a05fc808803b000a082c00787a90db1003e030800f007a00cc15c8dcf1b4e091c6554061856a018466e823b19750186129823d1c0d003e0088063001e091c6e7809f054601846d5400f8022369c15c82a3001e01846cd4063802232ac15c82a3001e327c030c1f51ce100ee09f85548067003c15a8c8d04a634a2007cc8519ee091c67e400b803200140138321046e002c18a831b001e1aac0818f770b9a018489c8033007647e4652823b196500ee11b80170076094c1238cf7057246346d3403b846e005c01d82b305724634655403b990a08ec6434033846e005c0db809f007600cc6444061826a461a01dc237002e027c0198cfd047a3422019c017056646346e7400f804e13540058019000a0c8411b80170066003c01d80630496095c0fc8dc91b3e07cc085806119fa027c1508c9b03b636aa030c12700c243746a140639946335c14d82b3056a32fc6448f3b193500ee0078033004e13540058019000a08dc00b8ca704be09541248ca5193a07cc085803b1956076c64f82a1190a049c09a8c8f0b02437201dc005003232940138321046e005c15c82a3190a327c89a82fd03c1003e019802709aa006400581a7202200141908237002e07c444c838d001e042c85483bf0d5a1ea43d1806304be0924657803b1969018e1df80630496336466983ad0d45018e6ff8e01089e06c4351403380160c5400c8005004e0c8411b80170066438c107862d0cd6018c03482471d0a39dc15c82a31a4e4154715406999d6337c15c82a31916415466040639c1e386415c82a31a1641546f54033804e0c8411b803302aa08b2019c0191f9d003e1c6903103d5002e0078019000a08dc00b8043006607e40fd800b1cee094c66f400b846e010c005816c8083))) (q (q (ReplayFast.packedGroup 6 0x5345fe85170f92066a00ec01500ca002a006c4af03162ea40ec800d03a9003e0078009005e2f4200dc7a10033002408b4015805e00245f9400d8bf60032009c00903cd004600481d2800b0014017809d028a1b64641811917a230245fb8bfd035a1d6c28488ad136d003e00280c880131e8c004400d8f32484a000c00100e1002e088800b0f462902005c78d000f002c0178009000e078c0018a2a8017077c003c0070012074c017800b001204446058013056e0d5c00686a317ee077454b917517fa18443ab861b0e86001429a800f16923f240748bd1035a10fc78c805d08fa22f419d8f6f1e5221ac1a08403136e42bc0618c57014203ba007c1dd152e45d45fe875702f24434015820d17e622f490b858701161a745ff80e5112100360068bff0c26485c251400d8eae2fdc0ee8a9722ea3c7c5b48bfd17a2085c0d684810795002e00487a503ce08640178c0b17ee1d5c00584b9001a2ffc54b80110d463f3c78a8089029a2fcc8768f211166003a008cc0b0eae2fdc7b688bd1e52003e4db8016800f00240e980110c2a0024762811700e2004c0178a9718162fcc00a91750c361cbc2ec8bfd09f6001c0388a9722ea2ff405c894d0c2a3b1400286dd0e3a3fa45fb857922d6003c30784e3024a119475b8eb3108a475c5e84015822e01c430a8ec5152e302c5f991750c361cbc2ec8bfd09f60054003c0bf0b16001c10b82f300323c7c0c786a3022205dc243886711861e5200cc02317a1001e7e48b6917a21a8c0378007145500568ba894d0c2a3b14002871d0a8e04848b581672082003c759808305fe0b5413480168027026c04740118f5a0026008800900261ea44ea401383be000c0244011802e007404780090022005400c80131375006600982fd0d463d6400b800913ae26543ab8f2f117a3ca44db89c8802b002400a89831376006c4ca80191f1e1a8c0da800913ae005c227876b000a007c1ee80590c2603ac73c86cf1391006e0048072802b00240028017089e1dac01340118022005401a800900ed005600880090026275c4ca8483002a00663d589d2802b005c227876b01ce06a448b86ff030d004e0ef80028023005c00e808f097a004c00380108027004c35180170012275c23e8fd9117a3ca48d589c88023005c00e808f00261a8c0d6844f0022127c12680d28023005c1fb844f0012001400a84210022248a00ac017003a023c0b58005089e004c3d586a303c627bc520802108fa39ca009c3f7002e113c3b58009000a004c24b80b321e64a7c7a08fe10f56004400c801504060b7400d8027808e013a00dc017089e260c4e989a11e8a01640ff888d0415006649189aa802309fc71784810219000e017801b0032000c3d18cc917a1000e0c080030f4a1eac605894d03ce2f4478f8f0d143245b4351846516921ccc005814b034200347d9803703a600445fe80d717ed002e0b7808e800706040018c0718161eb45e8872f0c2a06d478f8f0d143245b43b086210d46119406a85790016023c03d8bff0b22101c0e8853317fa0bcc803855a801728640c0916d036a2534002818f02963ecc78b8053006e01ac005843d014a0e341958fd68007005c00087a91eb202645f489bb17ce000c05e88471e2e01640a680b0803300140178a97002e00043d48995156a113c00c401b800a00bc0038a97002e00043d4843b132a2ad400cc0471549001e00387a30f3e1e8460381e70032023c78b8847029a459405f40198eb625340c08051115a22d440e88611be62ffc309907f00320b9435181c31691001e0038189011d001e0c080070f4a1eac0d08c0b129a079c006801b029a074c2328017087e18440d68173017a2d240e2856706a9001e0c080071816311c3d48c4903520682003c0070876005a003c007002607946038b490e5e008e0628016800f009c3af861b035a0fdc351847d1e3222f445f8f6f0d3a21cc7a981ef0806100419d83390052301c4a687ad0b5a02fc2c5860b10d6028c35b8007041a008c259801a800f182c2ea894f01223eac7d0870b0d22001c0a7815717ed00a635180170f5200b41268967002a2d6a013c1ad0ed610fc3d680170026211c351814704ee006a011c1810102068403c815b01ba3d5c005402187b60f6451e401f82a60962008c01101e100560088014803700446bf4019802203ea009c01104f9003e00880de801b0044409400b8022008a004c00d0002016400483210032003c0098153003e002c61c87ab186a096400d400b8f56002a00fc00f003200241908017089e007c3a187a52232247200fc017089e0064005801b8f5230da005c00d00b2000400483210032003c009815300160c8c00d86e518422bbc623869309ea30ba00dcb4b16b22b2434984f5169d004e0e58a40801f002c004832100321bbc00680590002005c007844f003e004c3d48a3e80270c8c00b844f0f521aac5768c1f0026019c00d813119d9007e3d28c1f147e30dc61681531175003e3d5800b00120c8400c86ef0646003402c800500021aac74c87a9001e34d409a81311d2a338c2898a31183e093c60e400f800a0c8c3558e99001a00040de8d9321ae437c0078e7b19c6097c4f7401b838234ea007cd931cf6435c0cc90df19c5002e004832100320c8c00680050002005c76287a90f5602d436c86ef00b2005c047800b001e) (ReplayFast.packedGroup 2 0x240f4400d80122a5a002c0090f3e00bc6048009001e1e84002800d022e1e8405f8f45001500363d08005017e003c02a801a800b071c0018009001e00bc3cf83f7001a27048ba8005002d003600e80090c26003c01787a1002a002c08b8bf70bb60034351802502ee025c0f186ff138216a47a5917509c6)) (q (ReplayFast.packedGroup 1 0x600880070f3e001c0098001001a0014001800b0f42087476280190d46184c1ee87311f2a0022000c0070f420774005800100310036017800c8013) (ReplayFast.packedGroup 0 0x1400081c70005000600081df0019001600081e30015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25531 : (runProg 6 (evenMask 217) (s25531,get4 s25531 0) p25531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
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
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  intro h14 h16 h56 h78 h86 h92 h102 h108 h112 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s25531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,(R Z4963 u86 86),Z906,Z906⟩,⟨Z1489,Z5776,Z1489,Z1489⟩,⟨(R u109 Z2327 109),(R Z7523 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z181,Z3774,Z181,Z181⟩,⟨Z1065,Z5248,Z1065,Z1065⟩,⟨Z1587,(R Z6533 u92 92),Z1587,Z1587⟩,⟨(R u113 Z2604 113),(R Z7744 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z353,Z4266,Z353,Z353⟩,⟨Z1201,(R (R Z5446 u86 86) u102 102),Z1201,Z1201⟩,⟨(R u107 Z1827 107),Z6938,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2949⟩,⟨⟨(R u107 Z545 107),(R Z4743 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1329,(R (R Z5613 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u112 Z2080 112),(R Z7248 u92 92),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z960,Z5009,Z960,Z960⟩,⟨Z1514,(R (R Z5813 u56 56) u120 120),Z1514,Z1514⟩,⟨(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),Z7573,(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1103,Z5283,Z1103,Z1103⟩,⟨Z1609,Z6781,Z1609,Z1609⟩,⟨Z2669,Z7801,Z2669,Z2669⟩⟩,⟨⟨(R u16 Z373 16),Z4398,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1235,(R (R (R Z5503 u56 56) u86 86) u120 120),Z1235,Z1235⟩,⟨Z1870,Z6978,Z1870,Z1870⟩,Z2993⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4795 u56 56) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1357 u92 92),Z5650,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2178,Z7402,Z2178,Z2178⟩,(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z994,(R (R Z5053 u56 56) u120 120),Z994,Z994⟩,⟨(R u14 Z1531 14),(R (R Z5858 u56 56) u120 120),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u113 Z2517 113),(R Z7643 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,Z3884,Z263,Z263⟩,⟨Z1152,Z5327,Z1152,Z1152⟩,⟨(R u16 Z1628 16),Z6813,(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u1 Z414 1),Z4514,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,(R (R Z5538 u56 56) u120 120),Z1279,Z1279⟩,⟨Z1955,Z7068,Z1955,Z1955⟩,Z3047⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R Z4864 u56 56) u120 120),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R Z1408 u92 92),(R (R Z5689 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2224 43),Z7435,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,(R Z5215 u86 86),Z1016,Z1016⟩,⟨(R (R Z1570 u78 78) u86 86),Z6350,(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u113 Z2550 113),Z7683,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z329,Z4044,Z329,Z329⟩,⟨Z1182,Z5387,Z1182,Z1182⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6852,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2801⟩,⟨⟨Z499,Z4688,Z499,Z499⟩,⟨Z1312,Z5585,Z1312,Z1312⟩,⟨Z2026,Z7193,Z2026,Z2026⟩,(R u109 Z3141 109)⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4925,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1425,(R (R Z5739 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u45 Z2300 45),Z7463,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z929,Z4977,Z929,Z929⟩,⟨Z1493,(R (R Z5784 u56 56) u120 120),Z1493,Z1493⟩,⟨(R u45 Z2335 45),(R Z7528 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z185,Z3800,Z185,Z185⟩,⟨Z1088,Z5257,Z1088,Z1088⟩,⟨Z1591,(R Z6721 u92 92),Z1591,Z1591⟩,⟨(R u113 Z2616 113),Z7771,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z359,(R Z4318 u86 86),Z359,Z359⟩,⟨Z1209,(R Z5458 u86 86),Z1209,Z1209⟩,⟨Z1843,(R Z6949 u92 92),Z1843,Z1843⟩,Z2959⟩,⟨⟨(R u107 Z556 107),Z4750,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1339,(R (R Z5621 u56 56) u120 120),Z1339,Z1339⟩,⟨(R (R Z2098 u102 102) u120 120),(R Z7255 u92 92),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,Z5015,Z979,Z979⟩,⟨Z1518,(R Z5827 u102 102),Z1518,Z1518⟩,⟨(R u49 Z2505 49),(R Z7588 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,(R (R Z5294 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1614,Z6788,Z1614,Z1614⟩,(R Z2677 u120 120)⟩,⟨⟨Z383,Z4418,Z383,Z383⟩,⟨(R (R Z1250 u86 86) u120 120),Z5509,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R Z1884 u108 108),(R Z6997 u92 92),(R Z1884 u108 108),(R Z1884 u108 108)⟩,Z2997⟩,⟨⟨Z618,(R Z4812 u86 86),Z618,Z618⟩,⟨Z1362,(R (R Z5659 u56 56) u120 120),Z1362,Z1362⟩,⟨(R Z2202 u108 108),Z7411,(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R u128 (R u112 Z3306 112) 128)⟩⟩,⟨⟨⟨Z87,Z3674,Z87,Z87⟩,⟨Z998,Z5194,Z998,Z998⟩,⟨(R u14 Z1536 14),(R (R Z5871 u56 56) u120 120),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨Z2522,(R Z7648 u92 92),Z2522,Z2522⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3976,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1158,(R (R Z5336 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u16 Z1637 16),Z6821,(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z440 65),Z4548,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1287,(R (R Z5547 u56 56) u120 120),Z1287,Z1287⟩,⟨Z1965,Z7090,Z1965,Z1965⟩,(R Z3074 u64 64)⟩,⟨⟨(R u16 Z729 16),(R (R (R Z4879 u56 56) u102 102) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1412,(R (R Z5704 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u107 Z2234 107),(R Z7445 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3436⟩⟩,⟨⟨⟨Z162,Z3719,Z162,Z162⟩,⟨Z1022,(R Z5221 u86 86),Z1022,Z1022⟩,⟨Z1574,(R Z6410 u92 92),Z1574,Z1574⟩,⟨(R u113 Z2554 113),Z7697,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,⟨Z1186,Z5405,Z1186,Z1186⟩,⟨Z1754,Z6864,Z1754,Z1754⟩,(R Z2834 u120 120)⟩,⟨⟨(R Z506 u78 78),(R (R Z4716 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1316,(R (R Z5594 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2035,(R Z7205 u92 92),Z2035,Z2035⟩,Z3153⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4943,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1429,(R (R Z5748 u56 56) u120 120),Z1429,Z1429⟩,⟨(R u45 Z2310 45),Z7492,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R (R Z4987 u56 56) u120 120),Z933,Z933⟩,⟨Z1501,(R (R (R Z5792 u56 56) u102 102) u120 120),Z1501,Z1501⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7535,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z189,Z3833,Z189,Z189⟩,⟨(R Z1093 u86 86),Z5265,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1601,Z6750,Z1601,Z1601⟩,⟨Z2637,Z7778,Z2637,Z2637⟩⟩,⟨⟨(R u16 Z364 16),(R (R (R Z4356 u56 56) u86 86) u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1222,(R Z5463 u86 86),Z1222,Z1222⟩,⟨Z1853,Z6962,Z1853,Z1853⟩,Z2965⟩,⟨⟨Z565,Z4773,Z565,Z565⟩,⟨Z1343,(R (R Z5634 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7261,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,(R (R Z5025 u56 56) u120 120),Z985,Z985⟩,⟨(R u14 Z1522 14),(R Z5835 u102 102),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u113 Z2509 113),Z7600,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,Z5301,Z1111,Z1111⟩,⟨Z1618,(R Z6796 u92 92),Z1618,Z1618⟩,(R u49 Z2688 49)⟩,⟨⟨Z391,(R (R Z4454 u56 56) u120 120),Z391,Z391⟩,⟨Z1254,Z5520,Z1254,Z1254⟩,⟨(R Z1889 u108 108),Z7004,(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u109 Z657 109),Z4835,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1384,(R Z5664 u102 102),Z1384,Z1384⟩,⟨(R u43 Z2210 43),Z7418,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1002,Z5198,Z1002,Z1002⟩,⟨Z1541,Z6054,Z1541,Z1541⟩,⟨(R u49 Z2526 49),Z7653,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4012,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1173,Z5349,Z1173,Z1173⟩,⟨Z1653,Z6827,Z1653,Z1653⟩,(R Z2757 u56 56)⟩,⟨⟨(R u14 Z471 14),(R (R Z4576 u56 56) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1304,(R Z5565 u102 102),Z1304,Z1304⟩,⟨Z1999,Z7140,Z1999,Z1999⟩,(R u128 Z3089 128)⟩,⟨⟨Z764,Z4891,Z764,Z764⟩,⟨Z1417,(R (R Z5713 u56 56) u120 120),Z1417,Z1417⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R Z7450 u92 92),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3454⟩⟩,⟨⟨⟨Z166,Z3735,Z166,Z166⟩,⟨Z1031,Z5236,Z1031,Z1031⟩,⟨Z1578,Z6426,Z1578,Z1578⟩,⟨(R u113 Z2558 113),Z7708,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z4214,Z341,Z341⟩,⟨Z1192,Z5415,Z1192,Z1192⟩,⟨(R Z1779 u102 102),Z6905,(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R Z2838 u120 120)⟩,⟨⟨(R Z510 u78 78),Z4732,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1320,Z5598,Z1320,Z1320⟩,⟨(R Z2044 u111 111),Z7218,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4952 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1434,Z5752,Z1434,Z1434⟩,⟨(R u109 Z2315 109),Z7503,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z944,(R (R Z4998 u56 56) u120 120),Z944,Z944⟩,⟨Z1507,Z5800,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7557,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z193,Z3854,Z193,Z193⟩,⟨Z1099,Z5274,Z1099,Z1099⟩,⟨Z1605,Z6755,Z1605,Z1605⟩,⟨Z2652,Z7788,Z2652,Z2652⟩⟩,⟨⟨Z369,Z4380,Z369,Z369⟩,⟨(R Z1226 u56 56),(R (R Z5485 u86 86) u102 102),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1861,Z6968,Z1861,Z1861⟩,Z2982⟩,⟨⟨(R u16 Z582 16),Z4782,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1353,Z5641,Z1353,Z1353⟩,⟨Z2155,Z7290,Z2155,Z2155⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R (R Z5043 u56 56) u120 120),Z990,Z990⟩,⟨Z1526,(R (R Z5849 u56 56) u120 120),Z1526,Z1526⟩,⟨(R u113 Z2513 113),Z7608,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1115,Z5310,Z1115,Z1115⟩,⟨Z1623,Z6801,Z1623,Z1623⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z400 u80 80),Z4464,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1266,Z5529,Z1266,Z1266⟩,⟨(R Z1939 u102 102),Z7027,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u109 Z664 109),Z4846,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1400,Z5669,Z1400,Z1400⟩,⟨(R u43 Z2214 43),Z7426,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,Z5207,Z1006,Z1006⟩,⟨Z1558,Z6182,Z1558,Z1558⟩,⟨(R u49 Z2530 49),Z7657,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z315,(R (R Z4036 u56 56) u120 120),Z315,Z315⟩,⟨Z1178,Z5375,Z1178,Z1178⟩,⟨(R (R Z1672 u80 80) u92 92),(R Z6840 u92 92),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,(R (R (R Z2784 u86 86) u102 102) u120 120)⟩,⟨⟨(R u14 Z478 14),(R (R (R Z4636 u56 56) u102 102) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1308,(R (R Z5581 u56 56) u120 120),Z1308,Z1308⟩,⟨Z2018,Z7189,Z2018,Z2018⟩,(R u45 Z3111 45)⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4901,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1421,(R Z5726 u102 102),Z1421,Z1421⟩,⟨(R u43 Z2250 43),Z7456,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3463⟩⟩,⟨⟨⟨Z175,Z3765,Z175,Z175⟩,⟨Z1038,Z5244,Z1038,Z1038⟩,⟨Z1583,Z6442,Z1583,Z1583⟩,⟨(R u49 Z2579 49),(R Z7737 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z347,(R (R Z4239 u56 56) u120 120),Z347,Z347⟩,⟨Z1196,(R Z5437 u86 86),Z1196,Z1196⟩,⟨Z1784,Z6933,Z1784,Z1784⟩,(R u113 Z2924 113)⟩,⟨⟨(R u43 Z528 43),Z4737,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1324,Z5607,Z1324,Z1324⟩,⟨Z2049,Z7234,Z2049,Z2049⟩,(R Z3184 u64 64)⟩,⟨⟨Z883,(R Z4957 u86 86),Z883,Z883⟩,⟨Z1467,(R Z5765 u102 102),Z1467,Z1467⟩,⟨(R u109 Z2323 109),Z7508,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3553,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z907,(R Z4965 u86 86),Z907,Z907⟩,⟨Z1490,Z5777,Z1490,Z1490⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7524 u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z182,Z3793,Z182,Z182⟩,⟨Z1068,(R (R Z5254 u56 56) u120 120),Z1068,Z1068⟩,⟨Z1588,Z6585,Z1588,Z1588⟩,⟨(R u113 Z2605 113),(R Z7749 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,(R (R Z4298 u56 56) u120 120),Z354,Z354⟩,⟨Z1202,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1202,Z1202⟩,⟨Z1833,Z6941,Z1833,Z1833⟩,Z2950⟩,⟨⟨(R u107 Z547 107),(R (R Z4747 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1330,Z5614,Z1330,Z1330⟩,⟨Z2082,(R Z7249 u92 92),Z2082,Z2082⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,Z5010,Z967,Z967⟩,⟨Z1515,Z5814,Z1515,Z1515⟩,⟨(R u49 Z2490 49),Z7574,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3862,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1104,(R Z5286 u102 102),Z1104,Z1104⟩,⟨Z1610,(R Z6783 u92 92),Z1610,Z1610⟩,Z2674⟩,⟨⟨Z376,(R (R Z4406 u56 56) u120 120),Z376,Z376⟩,⟨Z1244,(R (R (R Z5504 u56 56) u86 86) u120 120),Z1244,Z1244⟩,⟨Z1876,Z6979,Z1876,Z1876⟩,Z2994⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4800 u86 86),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1359 u92 92),Z5651,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2180,Z7403,Z2180,Z2180⟩,(R u128 (R u112 Z3300 112) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,Z5054,Z995,Z995⟩,⟨Z1532,(R (R Z5859 u56 56) u120 120),Z1532,Z1532⟩,⟨(R u113 Z2518 113),(R Z7644 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3885,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1154,Z5328,Z1154,Z1154⟩,⟨(R u16 Z1631 16),Z6818,(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u113 Z2719 113)⟩,⟨⟨Z429,Z4516,Z429,Z429⟩,⟨Z1281,Z5539,Z1281,Z1281⟩,⟨Z1959,(R Z7072 u92 92),Z1959,Z1959⟩,Z3052⟩,⟨⟨(R u14 Z688 14),Z4865,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1409 u92 92),(R (R Z5694 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2225 43),Z7440,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3397⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨Z1018,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1018,Z1018⟩,⟨(R (R Z1571 u78 78) u86 86),Z6354,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u113 Z2551 113),(R Z7688 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z330,Z4072,Z330,Z330⟩,⟨Z1183,(R (R (R Z5393 u56 56) u102 102) u120 120),Z1183,Z1183⟩,⟨Z1731,Z6853,Z1731,Z1731⟩,Z2804⟩,⟨⟨Z500,(R (R Z4710 u56 56) u120 120),Z500,Z500⟩,⟨Z1313,Z5586,Z1313,Z1313⟩,⟨Z2028,Z7198,Z2028,Z2028⟩,(R u109 Z3147 109)⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4927,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1426,Z5740,Z1426,Z1426⟩,⟨(R u45 Z2301 45),Z7464,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z930 u86 86),Z4978,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1494,(R (R Z5785 u56 56) u120 120),Z1494,Z1494⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7529 u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z186,Z3811,Z186,Z186⟩,⟨(R Z1089 u86 86),Z5258,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1592,Z6726,Z1592,Z1592⟩,⟨(R u113 Z2617 113),Z7772,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,(R Z4322 u86 86),Z360,Z360⟩,⟨Z1212,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1212,Z1212⟩,⟨Z1847,Z6954,Z1847,Z1847⟩,Z2960⟩,⟨⟨(R u107 Z557 107),(R Z4769 u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1340,Z5622,Z1340,Z1340⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7257,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R (R Z5017 u56 56) u120 120),Z980,Z980⟩,⟨Z1519,(R (R (R Z5832 u56 56) u102 102) u120 120),Z1519,Z1519⟩,⟨(R u113 Z2506 113),(R Z7592 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,Z5296,Z1108,Z1108⟩,⟨Z1615,Z6789,Z1615,Z1615⟩,(R Z2679 u120 120)⟩,⟨⟨Z385,Z4420,Z385,Z385⟩,⟨(R (R Z1251 u86 86) u120 120),Z5510,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R Z1885 u108 108),(R Z6998 u92 92),(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z2998⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4822 u56 56) u120 120),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1365,Z5660,Z1365,Z1365⟩,⟨(R Z2203 u108 108),(R Z7413 u92 92),(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R u128 (R u112 Z3309 112) 128)⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨Z999,Z5195,Z999,Z999⟩,⟨Z1537,Z5872,Z1537,Z1537⟩,⟨(R u49 Z2523 49),(R Z7649 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4002,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1160,Z5339,Z1160,Z1160⟩,⟨(R u16 Z1639 16),Z6822,(R u16 Z1639 16),(R u16 Z1639 16)⟩,Z2742⟩,⟨⟨Z455,(R (R Z4573 u56 56) u120 120),Z455,Z455⟩,⟨Z1292,(R (R Z5555 u56 56) u120 120),Z1292,Z1292⟩,⟨Z1967,Z7098,Z1967,Z1967⟩,(R Z3075 u64 64)⟩,⟨⟨(R u16 Z730 16),(R Z4882 u102 102),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1414,Z5705,Z1414,Z1414⟩,⟨(R u107 Z2238 107),(R Z7447 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3437⟩⟩,⟨⟨⟨Z163,Z3721,Z163,Z163⟩,⟨Z1025,(R (R Z5231 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1575,Z6414,Z1575,Z1575⟩,⟨(R u113 Z2555 113),Z7700,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,(R (R Z4106 u56 56) u120 120),Z335,Z335⟩,⟨Z1187,(R (R Z5412 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1755,Z6874,Z1755,Z1755⟩,(R Z2835 u120 120)⟩,⟨⟨(R Z507 u78 78),(R (R Z4718 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1317,Z5595,Z1317,Z1317⟩,⟨Z2038,Z7206,Z2038,Z2038⟩,Z3158⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4944 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1431,(R (R Z5749 u56 56) u120 120),Z1431,Z1431⟩,⟨(R u45 Z2311 45),Z7496,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z934 u86 86),Z4988,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1503,(R Z5793 u102 102),Z1503,Z1503⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7536,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨Z190,Z3842,Z190,Z190⟩,⟨Z1096,Z5267,Z1096,Z1096⟩,⟨Z1602,Z6751,Z1602,Z1602⟩,⟨Z2648,Z7779,Z2648,Z2648⟩⟩,⟨⟨Z365,(R Z4358 u86 86),Z365,Z365⟩,⟨(R Z1223 u56 56),(R (R (R Z5469 u56 56) u86 86) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1856,Z6963,Z1856,Z1856⟩,Z2968⟩,⟨⟨(R u16 Z576 16),Z4774,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1350,Z5635,Z1350,Z1350⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7262,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R (R (R Z5032 u56 56) u102 102) u120 120),Z986,Z986⟩,⟨Z1523,(R (R Z5839 u56 56) u120 120),Z1523,Z1523⟩,⟨(R u113 Z2510 113),Z7601,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1112,(R (R Z5307 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1620,Z6797,Z1620,Z1620⟩,(R u49 Z2694 49)⟩,⟨⟨Z392,(R (R Z4456 u56 56) u120 120),Z392,Z392⟩,⟨Z1255,Z5521,Z1255,Z1255⟩,⟨Z1890,Z7005,Z1890,Z1890⟩,(R u43 Z3018 43)⟩,⟨⟨(R u109 Z659 109),Z4836,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1385,Z5665,Z1385,Z1385⟩,⟨(R u43 Z2211 43),Z7419,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,(R Z5200 u102 102),Z1003,Z1003⟩,⟨Z1546,Z6086,Z1546,Z1546⟩,⟨(R u49 Z2527 49),Z7654,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (R Z4033 u56 56) u120 120),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1175,Z5362,Z1175,Z1175⟩,⟨(R u128 Z1655 128),(R Z6829 u92 92),(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R (R Z2781 u102 102) u120 120)⟩,⟨⟨(R u14 Z472 14),Z4578,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1305,(R (R Z5568 u56 56) u120 120),Z1305,Z1305⟩,⟨Z2006,Z7141,Z2006,Z2006⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4898 u56 56) u120 120),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1418,Z5715,Z1418,Z1418⟩,⟨(R u43 Z2244 43),(R Z7451 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3455⟩⟩,⟨⟨⟨Z167,Z3739,Z167,Z167⟩,⟨Z1034,Z5237,Z1034,Z1034⟩,⟨Z1579,Z6430,Z1579,Z1579⟩,⟨Z2574,(R Z7733 u92 92),Z2574,Z2574⟩⟩,⟨⟨Z343,Z4216,Z343,Z343⟩,⟨Z1193,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1193,Z1193⟩,⟨(R Z1780 u102 102),Z6908,(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z511 u78 78),Z4734,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1321,(R (R Z5604 u56 56) u120 120),Z1321,Z1321⟩,⟨(R Z2046 u111 111),Z7223,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4953 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1435,(R (R Z5757 u56 56) u120 120),Z1435,Z1435⟩,⟨(R u109 Z2316 109),Z7504,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3587,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z957,Z4999,Z957,Z957⟩,⟨Z1509,(R (R Z5803 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7558,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨Z1100,Z5275,Z1100,Z1100⟩,⟨Z1606,Z6760,Z1606,Z1606⟩,⟨(R Z2653 u56 56),Z7791,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u16 Z370 16),Z4388,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1227 u56 56),(R (R (R Z5490 u56 56) u86 86) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1862,(R Z6972 u92 92),Z1862,Z1862⟩,Z2988⟩,⟨⟨Z589,Z4783,Z589,Z589⟩,⟨(R Z1354 u92 92),(R (R Z5647 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2175,Z7398,Z2175,Z2175⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,Z5044,Z991,Z991⟩,⟨(R u14 Z1527 14),Z5850,(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u113 Z2514 113),Z7628,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3881,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1148,Z5311,Z1148,Z1148⟩,⟨Z1624,Z6802,Z1624,Z1624⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z403 u80 80),Z4474,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1267,Z5530,Z1267,Z1267⟩,⟨Z1949,Z7028,Z1949,Z1949⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z665 u78 78),(R (R Z4855 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1403,Z5671,Z1403,Z1403⟩,⟨(R u43 Z2216 43),Z7429,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1007,(R Z5209 u86 86),Z1007,Z1007⟩,⟨(R (R Z1566 u78 78) u86 86),Z6298,(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u49 Z2531 49),Z7658,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z318,Z4038,Z318,Z318⟩,⟨Z1179,(R (R Z5378 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6843 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2785 u86 86) u102 102)⟩,⟨⟨Z488,(R (R Z4660 u56 56) u120 120),Z488,Z488⟩,⟨Z1309,(R (R Z5582 u56 56) u120 120),Z1309,Z1309⟩,⟨Z2020,Z7190,Z2020,Z2020⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z776 u111 111),Z4902,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1422,(R (R (R Z5728 u56 56) u102 102) u120 120),Z1422,Z1422⟩,⟨(R u43 Z2251 43),Z7457,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3464⟩⟩,⟨⟨⟨Z178,Z3769,Z178,Z178⟩,⟨(R Z1040 u92 92),Z5245,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1584,Z6450,Z1584,Z1584⟩,⟨(R u49 Z2588 49),(R Z7738 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z349,(R (R Z4240 u56 56) u120 120),Z349,Z349⟩,⟨Z1197,(R (R (R Z5439 u56 56) u86 86) u120 120),Z1197,Z1197⟩,⟨(R u43 Z1789 43),Z6934,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 Z531 43),Z4738,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1325,Z5608,Z1325,Z1325⟩,⟨Z2050,(R Z7238 u92 92),Z2050,Z2050⟩,(R u128 Z3186 128)⟩,⟨⟨Z894,(R (R Z4958 u86 86) u102 102),Z894,Z894⟩,⟨Z1468,(R Z5766 u102 102),Z1468,Z1468⟩,⟨(R u109 Z2324 109),Z7510,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z923,Z4967,Z923,Z923⟩,⟨Z1491,Z5778,Z1491,Z1491⟩,⟨Z2329,(R Z7526 u92 92),Z2329,Z2329⟩⟩,⟨⟨Z183,Z3794,Z183,Z183⟩,⟨Z1082,Z5255,Z1082,Z1082⟩,⟨Z1589,Z6716,Z1589,Z1589⟩,⟨(R u113 Z2613 113),(R Z7759 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z356,(R (R Z4300 u56 56) u120 120),Z356,Z356⟩,⟨Z1203,(R Z5451 u86 86),Z1203,Z1203⟩,⟨Z1837,Z6942,Z1837,Z1837⟩,Z2953⟩,⟨⟨(R u107 Z548 107),Z4748,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1333,Z5615,Z1333,Z1333⟩,⟨(R u112 Z2084 112),(R Z7253 u92 92),(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨Z970,Z5011,Z970,Z970⟩,⟨Z1516,Z5816,Z1516,Z1516⟩,⟨(R u49 Z2493 49),Z7579,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1105,(R (R (R Z5288 u56 56) u102 102) u120 120),Z1105,Z1105⟩,⟨Z1611,Z6784,Z1611,Z1611⟩,(R Z2675 u120 120)⟩,⟨⟨Z380,(R (R Z4408 u56 56) u120 120),Z380,Z380⟩,⟨(R Z1248 u86 86),(R (R (R Z5505 u56 56) u86 86) u120 120),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z1879,(R Z6992 u92 92),Z1879,Z1879⟩,Z2995⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z4809 u56 56) u86 86) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1360,Z5652,Z1360,Z1360⟩,⟨Z2199,Z7406,Z2199,Z2199⟩,(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z996,Z5055,Z996,Z996⟩,⟨(R u14 Z1533 14),(R (R Z5869 u56 56) u120 120),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u113 Z2519 113),(R Z7645 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3886,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1155,Z5329,Z1155,Z1155⟩,⟨(R u16 Z1633 16),(R Z6819 u92 92),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4538 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1283,Z5540,Z1283,Z1283⟩,⟨Z1962,Z7077,Z1962,Z1962⟩,Z3067⟩,⟨⟨(R u14 Z696 14),Z4867,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R Z1410 u92 92),(R (R Z5702 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2232 107),Z7442,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3405⟩⟩,⟨⟨⟨Z159,Z3716,Z159,Z159⟩,⟨Z1019,(R Z5219 u86 86),Z1019,Z1019⟩,⟨Z1572,Z6402,Z1572,Z1572⟩,⟨(R u113 Z2552 113),(R Z7693 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,Z4076,Z331,Z331⟩,⟨Z1184,(R (R Z5399 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1742,Z6858,Z1742,Z1742⟩,Z2807⟩,⟨⟨Z501,(R (R Z4712 u56 56) u120 120),Z501,Z501⟩,⟨Z1314,Z5587,Z1314,Z1314⟩,⟨Z2029,Z7200,Z2029,Z2029⟩,(R u109 Z3150 109)⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z4933 u56 56) u120 120),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1427,Z5742,Z1427,Z1427⟩,⟨(R u45 Z2307 45),Z7479,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z931 u86 86),Z4981,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1497,Z5786,Z1497,Z1497⟩,⟨(R u45 Z2337 45),Z7532,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨(R Z1090 u86 86),Z5261,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1599,Z6727,Z1599,Z1599⟩,⟨Z2628,Z7773,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z361 16),(R Z4326 u86 86),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1215,(R Z5461 u86 86),Z1215,Z1215⟩,⟨Z1849,Z6959,Z1849,Z1849⟩,Z2962⟩,⟨⟨(R u107 Z558 107),Z4771,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1341,(R (R (R Z5628 u56 56) u102 102) u120 120),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7258,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,Z5018,Z983,Z983⟩,⟨Z1520,(R (R (R Z5833 u56 56) u102 102) u120 120),Z1520,Z1520⟩,⟨(R u113 Z2507 113),(R Z7593 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3873,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1109,(R (R Z5299 u56 56) u120 120),Z1109,Z1109⟩,⟨Z1616,Z6794,Z1616,Z1616⟩,(R Z2680 u120 120)⟩,⟨⟨Z386,Z4430,Z386,Z386⟩,⟨(R Z1252 u120 120),(R (R Z5517 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z1887 u108 108),Z7001,(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z2999⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4825,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1371,Z5661,Z1371,Z1371⟩,⟨(R Z2204 u108 108),Z7414,(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,Z5196,Z1000,Z1000⟩,⟨(R u14 Z1538 14),Z5978,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u49 Z2524 49),(R Z7650 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4008,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1164,Z5343,Z1164,Z1164⟩,⟨(R u16 Z1642 16),Z6824,(R u16 Z1642 16),(R u16 Z1642 16)⟩,Z2751⟩,⟨⟨Z459,(R (R Z4574 u56 56) u120 120),Z459,Z459⟩,⟨Z1293,Z5557,Z1293,Z1293⟩,⟨Z1968,Z7109,Z1968,Z1968⟩,(R Z3077 u64 64)⟩,⟨⟨(R u16 Z732 16),(R (R Z4885 u56 56) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1415,Z5706,Z1415,Z1415⟩,⟨(R u107 Z2239 107),(R Z7448 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3451⟩⟩,⟨⟨⟨Z164,Z3722,Z164,Z164⟩,⟨Z1027,Z5232,Z1027,Z1027⟩,⟨Z1576,Z6418,Z1576,Z1576⟩,⟨(R u113 Z2556 113),Z7701,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z336,(R (R Z4108 u56 56) u120 120),Z336,Z336⟩,⟨Z1189,(R (R Z5413 u56 56) u120 120),Z1189,Z1189⟩,⟨Z1772,Z6875,Z1772,Z1772⟩,(R Z2836 u120 120)⟩,⟨⟨(R Z508 u78 78),(R (R Z4720 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1318,Z5596,Z1318,Z1318⟩,⟨Z2041,Z7215,Z2041,Z2041⟩,Z3176⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4946,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1432,Z5750,Z1432,Z1432⟩,⟨(R u45 Z2312 45),Z7501,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z4989,Z936,Z936⟩,⟨Z1504,(R Z5794 u102 102),Z1504,Z1504⟩,⟨(R u112 (R u109 Z2358 109) 112),Z7537,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨Z191,Z3847,Z191,Z191⟩,⟨Z1097,(R Z5269 u102 102),Z1097,Z1097⟩,⟨Z1603,Z6752,Z1603,Z1603⟩,⟨(R Z2650 u56 56),Z7784,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z366,(R Z4360 u86 86),Z366,Z366⟩,⟨(R Z1224 u56 56),(R (R (R Z5477 u56 56) u86 86) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1858,Z6966,Z1858,Z1858⟩,Z2970⟩,⟨⟨(R u16 Z577 16),(R (R Z4780 u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1351,(R (R Z5639 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7263,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R Z5035 u102 102),Z988,Z988⟩,⟨Z1524,(R (R Z5847 u56 56) u120 120),Z1524,Z1524⟩,⟨(R u113 Z2511 113),Z7602,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1113,(R (R Z5308 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1621,Z6798,Z1621,Z1621⟩,(R u49 Z2699 49)⟩,⟨⟨Z395,Z4458,Z395,Z395⟩,⟨Z1257,Z5526,Z1257,Z1257⟩,⟨(R u45 Z1892 45),Z7006,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u109 Z660 109),Z4837,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1386,Z5666,Z1386,Z1386⟩,⟨(R u43 Z2212 43),(R Z7424 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,Z5201,Z1004,Z1004⟩,⟨Z1549,Z6118,Z1549,Z1549⟩,⟨(R u49 Z2528 49),Z7655,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,(R (R Z4034 u56 56) u120 120),Z300,Z300⟩,⟨Z1176,(R (R Z5369 u56 56) u120 120),Z1176,Z1176⟩,⟨(R u128 Z1660 128),Z6830,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R (R Z2782 u86 86) u120 120)⟩,⟨⟨Z475,Z4582,Z475,Z475⟩,⟨Z1306,Z5571,Z1306,Z1306⟩,⟨Z2008,Z7142,Z2008,Z2008⟩,Z3105⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4899 u56 56) u120 120),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1419,Z5716,Z1419,Z1419⟩,⟨(R u43 Z2245 43),Z7453,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3456⟩⟩,⟨⟨⟨Z172,Z3756,Z172,Z172⟩,⟨(R Z1036 u92 92),Z5241,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1581,Z6434,Z1581,Z1581⟩,⟨Z2575,(R Z7734 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z344,(R (R Z4237 u56 56) u120 120),Z344,Z344⟩,⟨Z1194,(R Z5431 u86 86),Z1194,Z1194⟩,⟨Z1781,Z6913,Z1781,Z1781⟩,Z2916⟩,⟨⟨Z512,Z4735,Z512,Z512⟩,⟨Z1322,Z5605,Z1322,Z1322⟩,⟨(R Z2047 u111 111),(R Z7228 u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4954 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1439,Z5758,Z1439,Z1439⟩,⟨(R u109 Z2317 109),Z7505,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,Z5000,Z958,Z958⟩,⟨Z1510,(R (R Z5811 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7568 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3859,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,Z5276,Z1101,Z1101⟩,⟨Z1607,Z6779,Z1607,Z1607⟩,⟨(R Z2654 u56 56),Z7792,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4392 u102 102),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1232,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1232,Z1232⟩,⟨Z1867,Z6973,Z1867,Z1867⟩,Z2991⟩,⟨⟨Z593,Z4787,Z593,Z593⟩,⟨(R Z1355 u92 92),(R (R Z5648 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2176,Z7399,Z2176,Z2176⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R (R Z5051 u56 56) u120 120),Z992,Z992⟩,⟨Z1528,Z5852,Z1528,Z1528⟩,⟨(R u113 Z2515 113),(R Z7633 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3882,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1149,Z5312,Z1149,Z1149⟩,⟨Z1625,Z6804,Z1625,Z1625⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z404 u80 80),(R (R Z4498 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1276,Z5531,Z1276,Z1276⟩,⟨Z1950,Z7031,Z1950,Z1950⟩,(R u107 Z3044 107)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4856,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1404,(R (R Z5676 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u43 Z2217 43),Z7430,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,(R Z5211 u86 86),Z1008,Z1008⟩,⟨(R Z1568 u78 78),(R Z6310 u92 92),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u49 Z2532 49),Z7663,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z320,Z4040,Z320,Z320⟩,⟨Z1180,(R Z5382 u102 102),Z1180,Z1180⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6844 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R (R Z2786 u86 86) u102 102) u120 120)⟩,⟨⟨Z489,(R (R Z4678 u56 56) u120 120),Z489,Z489⟩,⟨Z1310,(R (R Z5583 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2021,Z7191,Z2021,Z2021⟩,(R u45 Z3119 45)⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4903,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1423,(R Z5731 u102 102),Z1423,Z1423⟩,⟨(R u43 Z2252 43),Z7458,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3465⟩⟩,⟨⟨⟨Z179,Z3771,Z179,Z179⟩,⟨(R Z1041 u92 92),Z5246,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1585,(R Z6454 u92 92),Z1585,Z1585⟩,⟨(R u113 Z2602 113),(R Z7739 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z350,Z4249,Z350,Z350⟩,⟨Z1198,(R Z5440 u86 86),Z1198,Z1198⟩,⟨(R u43 Z1792 43),(R Z6936 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2942⟩,⟨⟨(R u43 Z532 43),Z4739,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1326,(R Z5609 u102 102),Z1326,Z1326⟩,⟨Z2053,Z7239,Z2053,Z2053⟩,(R u128 Z3188 128)⟩,⟨⟨Z904,(R Z4959 u86 86),Z904,Z904⟩,⟨Z1471,(R (R Z5770 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u109 Z2325 109),(R Z7512 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R (R Z4975 u56 56) u120 120),Z924,Z924⟩,⟨Z1492,(R (R Z5783 u56 56) u120 120),Z1492,Z1492⟩,⟨(R u45 Z2334 45),(R Z7527 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z184,Z3799,Z184,Z184⟩,⟨Z1083,Z5256,Z1083,Z1083⟩,⟨Z1590,Z6717,Z1590,Z1590⟩,⟨(R u113 Z2614 113),(R Z7766 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4310,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1206,(R Z5453 u86 86),Z1206,Z1206⟩,⟨Z1840,Z6947,Z1840,Z1840⟩,Z2958⟩,⟨⟨(R u107 Z551 107),Z4749,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1338,Z5616,Z1338,Z1338⟩,⟨(R u112 Z2093 112),(R Z7254 u92 92),(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z5013 u102 102),Z971,Z971⟩,⟨Z1517,(R (R (R Z5824 u56 56) u102 102) u120 120),Z1517,Z1517⟩,⟨(R u49 Z2496 49),Z7584,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1106,(R Z5289 u102 102),Z1106,Z1106⟩,⟨Z1612,Z6785,Z1612,Z1612⟩,(R Z2676 u120 120)⟩,⟨⟨Z382,Z4412,Z382,Z382⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5507 u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z1882,(R Z6996 u92 92),Z1882,Z1882⟩,Z2996⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4810 u86 86),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1361,Z5653,Z1361,Z1361⟩,⟨Z2201,Z7407,Z2201,Z2201⟩,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,Z5056,Z997,Z997⟩,⟨(R u14 Z1535 14),(R (R Z5870 u56 56) u120 120),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u113 Z2521 113),(R Z7647 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3974,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1156,Z5330,Z1156,Z1156⟩,⟨Z1636,Z6820,Z1636,Z1636⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z437 65),(R (R Z4540 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1286,Z5541,Z1286,Z1286⟩,⟨Z1964,Z7086,Z1964,Z1964⟩,(R Z3073 u64 64)⟩,⟨⟨Z724,(R (R Z4872 u56 56) u120 120),Z724,Z724⟩,⟨(R Z1411 u92 92),(R (R Z5703 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2233 107),(R Z7444 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3434⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,⟨Z1021,(R Z5220 u86 86),Z1021,Z1021⟩,⟨Z1573,Z6406,Z1573,Z1573⟩,⟨(R u113 Z2553 113),(R Z7695 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z332,Z4082,Z332,Z332⟩,⟨Z1185,(R (R Z5404 u56 56) u120 120),Z1185,Z1185⟩,⟨Z1749,Z6863,Z1749,Z1749⟩,Z2833⟩,⟨⟨Z505,(R (R Z4714 u56 56) u120 120),Z505,Z505⟩,⟨Z1315,Z5588,Z1315,Z1315⟩,⟨Z2032,Z7203,Z2032,Z2032⟩,(R u109 Z3151 109)⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4934,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1428,(R (R Z5747 u56 56) u120 120),Z1428,Z1428⟩,⟨(R u45 Z2309 45),Z7489,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z932 u86 86),Z4982,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1500,Z5787,Z1500,Z1500⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7534,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z188,Z3830,Z188,Z188⟩,⟨(R Z1091 u86 86),(R (R Z5264 u56 56) u120 120),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1600,Z6733,Z1600,Z1600⟩,⟨Z2636,Z7774,Z2636,Z2636⟩⟩,⟨⟨Z363,(R (R (R Z4354 u56 56) u86 86) u120 120),Z363,Z363⟩,⟨Z1218,(R Z5462 u86 86),Z1218,Z1218⟩,⟨Z1850,(R Z6961 u92 92),Z1850,Z1850⟩,Z2964⟩,⟨⟨Z559,Z4772,Z559,Z559⟩,⟨Z1342,(R Z5629 u102 102),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7260,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,Z5019,Z984,Z984⟩,⟨Z1521,(R (R (R Z5834 u56 56) u102 102) u120 120),Z1521,Z1521⟩,⟨(R u113 Z2508 113),Z7597,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1110,Z5300,Z1110,Z1110⟩,⟨Z1617,Z6795,Z1617,Z1617⟩,(R u49 Z2682 49)⟩,⟨⟨Z389,Z4448,Z389,Z389⟩,⟨(R (R Z1253 u86 86) u120 120),Z5518,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R Z1888 u108 108),Z7002,(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u45 Z634 45),(R (R Z4834 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1383,Z5662,Z1383,Z1383⟩,⟨(R Z2205 u108 108),Z7415,(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,Z5197,Z1001,Z1001⟩,⟨(R u14 Z1539 14),Z6050,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u49 Z2525 49),Z7652,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4010,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1167,(R (R Z5348 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z1647 u64 64),Z6825,(R Z1647 u64 64),(R Z1647 u64 64)⟩,Z2754⟩,⟨⟨(R u14 Z466 14),(R (R Z4575 u56 56) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1301,(R (R (R Z5562 u56 56) u102 102) u120 120),Z1301,Z1301⟩,⟨Z1969,(R Z7128 u92 92),Z1969,Z1969⟩,(R Z3078 u64 64)⟩,⟨⟨Z750,(R (R Z4890 u56 56) u120 120),Z750,Z750⟩,⟨Z1416,Z5707,Z1416,Z1416⟩,⟨(R u107 Z2240 107),(R Z7449 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3452⟩⟩,⟨⟨⟨Z165,Z3733,Z165,Z165⟩,⟨Z1028,Z5235,Z1028,Z1028⟩,⟨Z1577,Z6422,Z1577,Z1577⟩,⟨(R u113 Z2557 113),Z7703,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z4116,Z340,Z340⟩,⟨Z1190,(R (R Z5414 u56 56) u120 120),Z1190,Z1190⟩,⟨(R Z1778 u102 102),Z6897,(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R Z2837 u120 120)⟩,⟨⟨Z509,Z4730,Z509,Z509⟩,⟨Z1319,Z5597,Z1319,Z1319⟩,⟨(R Z2043 u111 111),(R Z7217 u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4948 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1433,Z5751,Z1433,Z1433⟩,⟨(R u109 Z2314 109),(R Z7502 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,Z4992,Z941,Z941⟩,⟨Z1506,(R (R Z5798 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u109 Z2361 109),Z7547,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z192,Z3849,Z192,Z192⟩,⟨Z1098,(R (R Z5273 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1604,(R Z6754 u92 92),Z1604,Z1604⟩,⟨(R Z2651 u56 56),Z7787,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 Z367 16),Z4372,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1225 u56 56),(R (R (R (R Z5484 u56 56) u86 86) u102 102) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1859,Z6967,Z1859,Z1859⟩,Z2978⟩,⟨⟨Z579,Z4781,Z579,Z579⟩,⟨Z1352,Z5640,Z1352,Z1352⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7284,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R (R Z5038 u56 56) u120 120),Z989,Z989⟩,⟨(R u14 Z1525 14),(R (R Z5848 u56 56) u120 120),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u113 Z2512 113),Z7603,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z3879,Z244,Z244⟩,⟨Z1114,(R (R Z5309 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1622,Z6799,Z1622,Z1622⟩,(R u49 Z2700 49)⟩,⟨⟨Z398,Z4460,Z398,Z398⟩,⟨Z1258,(R (R Z5528 u56 56) u120 120),Z1258,Z1258⟩,⟨(R u109 Z1931 109),Z7012,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u109 Z663 109),(R (R Z4845 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1397,(R (R Z5668 u56 56) u120 120),Z1397,Z1397⟩,⟨(R u43 Z2213 43),Z7425,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,(R (R Z5204 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1552,Z6133,Z1552,Z1552⟩,⟨(R u49 Z2529 49),Z7656,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z310,(R (R Z4035 u56 56) u120 120),Z310,Z310⟩,⟨Z1177,Z5372,Z1177,Z1177⟩,⟨(R u128 Z1666 128),(R Z6839 u92 92),(R u128 Z1666 128),(R u128 Z1666 128)⟩,(R (R (R Z2783 u86 86) u102 102) u120 120)⟩,⟨⟨(R u14 Z477 14),(R (R Z4608 u56 56) u120 120),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1307,(R (R Z5573 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2017,Z7143,Z2017,Z2017⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z4900 u56 56) u120 120),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1420,(R (R Z5721 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u43 Z2246 43),Z7455,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3458⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,⟨(R Z1037 u92 92),(R (R Z5243 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1582,Z6438,Z1582,Z1582⟩,⟨(R u49 Z2576 49),(R Z7736 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z346,(R (R Z4238 u56 56) u120 120),Z346,Z346⟩,⟨Z1195,(R Z5432 u86 86),Z1195,Z1195⟩,⟨(R Z1782 u102 102),Z6932,(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u43 Z522 43),(R Z4736 u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1323,Z5606,Z1323,Z1323⟩,⟨(R Z2048 u111 111),Z7229,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3183⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4955 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1466,(R (R (R Z5764 u56 56) u102 102) u120 120),Z1466,Z1466⟩,⟨(R u109 Z2322 109),Z7507,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z959,(R (R Z5008 u56 56) u120 120),Z959,Z959⟩,⟨Z1513,(R (R Z5812 u56 56) u120 120),Z1513,Z1513⟩,⟨(R u128 (R u112 Z2475 112) 128),Z7569,(R u128 (R u112 Z2475 112) 128),(R u128 (R u112 Z2475 112) 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,(R (R Z5281 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1608,Z6780,Z1608,Z1608⟩,⟨Z2663,Z7798,Z2663,Z2663⟩⟩,⟨⟨Z372,Z4396,Z372,Z372⟩,⟨Z1233,(R Z5496 u86 86),Z1233,Z1233⟩,⟨Z1869,Z6977,Z1869,Z1869⟩,Z2992⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4790,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1356 u92 92),(R (R Z5649 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2177,(R Z7401 u92 92),Z2177,Z2177⟩,(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R (R Z5052 u56 56) u120 120),Z993,Z993⟩,⟨(R u14 Z1529 14),(R (R Z5857 u56 56) u120 120),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u113 Z2516 113),Z7634,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3883,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1151,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1151,Z1151⟩,⟨Z1626,(R Z6808 u92 92),Z1626,Z1626⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z405 u80 80),(R (R Z4500 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1278,Z5536,Z1278,Z1278⟩,⟨Z1953,Z7032,Z1953,Z1953⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z4860 u102 102),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R Z1407 u92 92),(R (R (R Z5683 u56 56) u102 102) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2222 43),(R Z7434 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1009,(R (R Z5214 u86 86) u102 102),Z1009,Z1009⟩,⟨(R (R Z1569 u78 78) u86 86),Z6330,(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R u113 Z2549 113),Z7678,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z4042,Z328,Z328⟩,⟨Z1181,(R (R Z5386 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6851,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2787⟩,⟨⟨Z495,(R (R Z4680 u56 56) u120 120),Z495,Z495⟩,⟨Z1311,Z5584,Z1311,Z1311⟩,⟨Z2022,(R Z7192 u92 92),Z2022,Z2022⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4922 u86 86),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1424,(R (R Z5734 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u45 Z2297 45),Z7459,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3488⟩⟩,⟨⟨⟨Z180,Z3773,Z180,Z180⟩,⟨Z1044,Z5247,Z1044,Z1044⟩,⟨Z1586,Z6458,Z1586,Z1586⟩,⟨(R u113 Z2603 113),(R Z7743 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z351,Z4251,Z351,Z351⟩,⟨Z1199,(R Z5443 u86 86),Z1199,Z1199⟩,⟨(R u107 Z1815 107),Z6937,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2946⟩,⟨⟨(R u107 Z542 107),Z4740,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1327,Z5611,Z1327,Z1327⟩,⟨Z2062,Z7246,Z2062,Z2062⟩,(R u128 Z3195 128)⟩,⟨⟨Z905,(R (R (R Z4962 u56 56) u86 86) u120 120),Z905,Z905⟩,⟨Z1477,(R (R Z5775 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u109 Z2326 109),(R Z7522 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25531 ok25531)
