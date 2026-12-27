import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s41221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16711884985) (lf 104463537242132) (lf 57349)) (node (lf 26940786647049) (lf 13087719478) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302181895) (lf 6198817661073102192664) (lf 5302181895) (lf 5302181895)) (node (lf 876645) (lf 1004392886252634124) (lf 876645) (lf 876645))) (node (node (lf 9740205152083657170950) (lf 1144052860462170336) (lf 104465013637162) (lf 9740205152083657170950)) (node (lf 11068532865974057386020) (lf 1135014319085289502) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 112713566560397) (lf 8855193846986918133790) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205487820872) (lf 950373881993625642) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14295408787) (lf 3424567) (lf 1062957271447273532) (lf 14295408787)) (node (lf 93696104703966975552176150) (lf 1135030264486920288) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1080987069898653896) (lf 9372062974519473537064) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856929839) (lf 1062977069569114216) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220749) (lf 3260771) (lf 1220749) (lf 1220749)) (node (lf 1126004372998078634) (lf 109963377180726) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272265) (lf 9150666026733141884986) (lf 15101272265) (lf 15101272265)) (node (lf 16577880243) (lf 7674611223571009454092) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335435) (lf 17114816699) (lf 8707628904894762926116) (lf 1335435)) (node (lf 101716168335497) (lf 13826023502) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 927825091356901400) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1098994316951322636) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3293449) (lf 8781713122063677227050) (lf 2885804043)) (node (lf 4362477615) (lf 954870335600754742) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 8855337962174994251806) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 950373882396278832) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10268893331) (lf 3473729) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 113259898847256) (lf 1515577) (lf 1515577)) (node (lf 134705007206549) (lf 1080987063388209198) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203907735783) (lf 8707601867903835865096) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1581215) (lf 3457393) (lf 1581215) (lf 1581215)) (node (lf 140200551833759) (lf 136351925076026) (lf 140200551833759) (lf 140200551833759)) (node (lf 104576584825608356753915930) (lf 9371873836529263165504) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712114419) (lf 882782497342455820) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 11074084997) (lf 1139548161054703836) (lf 1071946878650122276) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 16912769148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 9150422813661565763608) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 950352990869733412) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3424537) (lf 1071953475719888944) (lf 1171471)) (node (lf 131954281685160) (lf 954870336271843392) (lf 131954281685160) (lf 131954281685160)) (node (lf 8191291231262545068174) (lf 1134999473395974184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846266603) (lf 1044957721445335096) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330573028832560988180) (lf 3440973) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416639129) (lf 123155906297886) (lf 12416639129) (lf 12416639129)) (node (lf 974871) (lf 9371864823832450269238) (lf 974871) (lf 974871)) (node (lf 62129856716849) (lf 8560117987306438590472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10773348921001831055364) (lf 3219847) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575601) (lf 131954818023496) (lf 12953575601) (lf 12953575601)) (node (lf 6510321749) (lf 9372026963314640552008) (lf 6510321749) (lf 6510321749)) (node (lf 8523817079) (lf 738668408241160206) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 11208302727) (lf 17114800369) (lf 882796790993616934) (lf 11208302727)) (node (lf 4093992997) (lf 1080971123154092056) (lf 4093992997) (lf 4093992997)) (node (lf 1679437) (lf 9150539907251877609496) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 1004399485067329574) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 3211559) (lf 936849882932019256) (lf 1204243)) (node (lf 12013838485) (lf 1144024269602144328) (lf 12013838485) (lf 12013838485)) (node (lf 12396716465226540220488) (lf 7527172394363048755240) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 110016824881924623630630988) (lf 130856849883196) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2080595987) (lf 3490135) (lf 2080595987) (lf 2080595987)) (node (lf 33539064487979) (lf 138549740404776) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002143725928598) (lf 8855301948771138011194) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16175177961) (lf 8707529812508821061644) (lf 16175177961) (lf 16175177961))) (node (node (lf 1035927981128999074) (lf 13086605347) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681115941660810297348) (lf 139651802185806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 9298276029010826690656) (lf 778319) (lf 778319)) (node (lf 9372063017957968363702) (lf 855781795265134606) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 155659) (lf 8389615731) (lf 6272640672762163413028) (lf 155659)) (node (lf 57727112224777) (lf 13087752250) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 7526983234382605828120) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 950356287794053132) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111943) (lf 1144050660901912768) (lf 1062942977796046890) (lf 110512261111943)) (node (lf 61026184060971) (lf 900812289282998307) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912724033677) (lf 900806791724908574) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205487591464) (lf 1071972721200316458) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14295441557) (lf 3277113) (lf 1098992666072973372) (lf 14295441557)) (node (lf 105015777091751) (lf 1144046259834699888) (lf 105015777091751) (lf 105015777091751)) (node (lf 679955) (lf 927847081589604398) (lf 679955) (lf 679955)) (node (lf 69826572574767) (lf 1071986467847127148) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120956615032972) (lf 3211625) (lf 120956615032972) (lf 120956615032972)) (node (lf 9224227823600260169882) (lf 123157516910646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711884953) (lf 7822320312737077985344) (lf 16711884953) (lf 16711884953)) (node (lf 68727597867123) (lf 6789194529629104635916) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1089541) (lf 2072701) (lf 855780697229885476) (lf 1089541)) (node (lf 97318121808009) (lf 14228676692) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877768) (lf 7084369463003828371480) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 122605076447246) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3162383) (lf 828759092486406192) (lf 13624254603)) (node (lf 62126769446959) (lf 1144021519950659638) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465414) (lf 9298077834343338311710) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579048063176) (lf 1062965522348212272) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10671546515) (lf 3178821) (lf 10671546515) (lf 10671546515)) (node (lf 31339772715033) (lf 136349643374616) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406036) (lf 9371783759039157452854) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773452495) (lf 8560036922513145774088) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1843353) (lf 3195253) (lf 1843353) (lf 1843353)) (node (lf 1144019871287689374) (lf 112163071557696) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2056413) (lf 9298239982621621616704) (lf 2056413) (lf 2056413)) (node (lf 139104933028069) (lf 1071933684510588940) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 13221601413) (lf 1720444884563640414) (lf 8707800041680603316260) (lf 13221601413)) (node (lf 3959808043) (lf 17046986878) (lf 3959808043) (lf 3959808043)) (node (lf 8560262142083443753096) (lf 7822284261949826400280) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 116009483075620) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789794823) (lf 3408159) (lf 1098982774495150128) (lf 43432789794823)) (node (lf 11289920813158002606098) (lf 1135014321366990912) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1712209) (lf 7822239234749645635624) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 116011630624828) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893321) (lf 3457359) (lf 10268893321) (lf 10268893321)) (node (lf 101717107875993) (lf 139648580960286) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777863) (lf 9298113876334496874550) (lf 1777863) (lf 1777863)) (node (lf 62129454063665) (lf 1044909887320457224) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (node (lf 1581233) (lf 113263388508236) (lf 1581233) (lf 1581233)) (node (lf 8389369941) (lf 9298113888429124780108) (lf 8389369941) (lf 8389369941)) (node (lf 8523800679) (lf 6494019603950962294798) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13355835527) (lf 17114734785) (lf 6789194546121779052586) (lf 13355835527)) (node (lf 7315365931) (lf 1135014318682636312) (lf 7315365931) (lf 7315365931)) (node (lf 44535388872717) (lf 9150593950447406153752) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 1044957720237375526) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013756563) (lf 3195179) (lf 7674728341350577111096) (lf 12013756563)) (node (lf 16443187365) (lf 1080976073842098252) (lf 16443187365) (lf 16443187365)) (node (lf 132505178595533) (lf 9150485872852442087464) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104396091621) (lf 127558315655272) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1302683) (lf 3440987) (lf 1302683) (lf 1302683)) (node (lf 11585104750433446281258) (lf 12885426222) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8120901717) (lf 7600959380553625829434) (lf 8120901717) (lf 8120901717)) (node (lf 16175177905) (lf 738667308729532428) (lf 16175177905) (lf 16175177905))) (node (node (lf 1384489) (lf 13087473688) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 138552693194836) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827023) (lf 9372081028500401651824) (lf 1827023) (lf 1827023)) (node (lf 66528306077753) (lf 882783596854083598) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1204357) (lf 8523833451) (lf 8560036937906308562980) (lf 1204357)) (node (lf 57728185999369) (lf 13087801408) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486430125394151096454) (lf 6715371531134182948888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 116007872462860) (lf 1876163) (lf 1876163))) (node (node (lf 110512261243017) (lf 3227907) (lf 1062953977073467434) (lf 110512261243017)) (node (lf 25841409253391) (lf 112163272884270) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 7379517371482252951582) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915977) (lf 950360688256548912) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14295408773) (lf 3473723) (lf 1099008059235991612) (lf 14295408773)) (node (lf 105015642742935) (lf 86871619387416) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 1135017065582231598) (lf 1728659) (lf 1728659)) (node (lf 69826438291503) (lf 6493884492663606050824) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1288081172555055118) (lf 3342697) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 8389140541) (lf 139650191573046) (lf 8389140541) (lf 8389140541)) (node (lf 1007709) (lf 9371846814931498893376) (lf 1007709) (lf 1007709)) (node (lf 68727597867093) (lf 7674638245168773726220) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 4630585349) (lf 14020088513050675347516) (lf 9002803831672416895012) (lf 4630585349)) (node (lf 128104447385737) (lf 15033983072) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013061) (lf 8264961083723387158552) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852630117) (lf 1004392886789505044) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3178773) (lf 8707691961886615994416) (lf 11476885643)) (node (lf 62126769446953) (lf 918841538850160698) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644899552838074382) (lf 9298167906335885885470) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579047833768) (lf 1098994319367241776) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12282159239) (lf 3293509) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 10603577374) (lf 66524816023593) (lf 66524816023593)) (node (lf 729159) (lf 8855301946572114755638) (lf 729159) (lf 729159)) (node (lf 1144046262788341966) (lf 8707628889501600137224) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 319523) (lf 3375481) (lf 319523) (lf 319523)) (node (lf 1441187618913452080) (lf 131954281152576) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1728715) (lf 7822338331533634011208) (lf 1728715) (lf 1728715)) (node (lf 16712114405) (lf 8707800028486463782924) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1105927) (lf 17114816703) (lf 8707628905994274553894) (lf 1105927)) (node (lf 128655344099490) (lf 107212584632344) (lf 128655344099490) (lf 128655344099490)) (node (lf 5167996939) (lf 7527172385566955733016) (lf 5167996939) (lf 5167996939)) (node (lf 1892455) (lf 950373881590972452) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3522847) (lf 8781587024572645507120) (lf 9961593105864873598982)) (node (lf 16308953267) (lf 927851487487967304) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 7822257249148155150376) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224444023324234301610) (lf 122609505796156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12416393365) (lf 3375445) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 105564391079976) (lf 12953526425) (lf 12953526425)) (node (lf 2023635) (lf 9298239977124063477814) (lf 2023635) (lf 2023635)) (node (lf 13577312604388730732592) (lf 6051171644292049518604) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88859811084653856798556166) (lf 3359103) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 136353133035596) (lf 614467) (lf 614467)) (node (lf 1843421) (lf 9372081009808703979598) (lf 1843421) (lf 1843421)) (node (lf 17114800375) (lf 8707628892800135020558) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1122313) (lf 16980582593) (lf 7674638261661448142890) (lf 1122313)) (node (lf 7315267621) (lf 878301993499017246) (lf 7315267621) (lf 7315267621)) (node (lf 100344237589254090412032012) (lf 9298275989428408090648) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642343) (lf 1004399485335765034) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46730922074117) (lf 3522863) (lf 9003056044246666379320) (lf 46730922074117)) (node (lf 134152768077972) (lf 1008922877850550356) (lf 134152768077972) (lf 134152768077972)) (node (lf 123709085556937) (lf 9371873823335123632168) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368016167116) (lf 130856850538606) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671579283) (lf 3408225) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 14227767342) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 9150485882748046737466) (lf 6510288921) (lf 6510288921)) (node (lf 132506789224625) (lf 8707601870102859120652) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 57727112241189) (lf 11275624488) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 138553498501216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 950356287525617672) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496543863466033208) (lf 1071961174449176590) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1204359) (lf 16980599019) (lf 855777398694952996) (lf 1204359)) (node (lf 128104447402149) (lf 13423370312) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 9150341748868272947224) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 950373879980359692) (lf 1892547) (lf 1892547))) (node (node (lf 900812294652502150) (lf 3350935) (lf 8707746001783609655338) (lf 900812294652502150)) (node (lf 11142328842871013457958) (lf 138551552344110) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8707800064226900869260) (lf 7822257243650597011486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789388489) (lf 116011228856368) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2080563219) (lf 3350935) (lf 9002947964452679057476) (lf 2080563219)) (node (lf 9076653869361651925142) (lf 102264782405656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 954876376337989678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 110621361578709332567834670) (lf 6493992579054663139336) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12819095695) (lf 3244399) (lf 12819095695) (lf 12819095695)) (node (lf 140200686117047) (lf 113262180548666) (lf 140200686117047) (lf 140200686117047)) (node (lf 679963) (lf 9298077853035035983936) (lf 679963) (lf 679963)) (node (lf 13724918087124272316500) (lf 801717703512834060) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 4630683653) (lf 16980599029) (lf 104464610983972) (lf 4630683653)) (node (lf 128105521160329) (lf 16107724912) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 9371765728147973521432) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 122605479100436) (lf 6778560549) (lf 6778560549))) (node (node (lf 1207006482449645572) (lf 3326229) (lf 882802288551755824) (lf 1207006482449645572)) (node (lf 131954281685160) (lf 1116999922454822970) (lf 131954281685160) (lf 131954281685160)) (node (lf 131405666967695) (lf 9298275992726942973982) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742763) (lf 116010825252920) (lf 7315742763) (lf 7315742763))) (node (node (lf 31337759301653) (lf 3424585) (lf 31337759301653) (lf 31337759301653)) (node (lf 11511308765289750265880) (lf 109961766567966) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 974931) (lf 7527172402059630149686) (lf 974931) (lf 974931)) (node (lf 62129856946257) (lf 8707655911099364409352) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1368227) (lf 3473785) (lf 1368227) (lf 1368227)) (node (lf 175926222979120) (lf 112163608428616) (lf 175926222979120) (lf 175926222979120)) (node (lf 1663131) (lf 9298113886230101524552) (lf 1663131) (lf 1663131)) (node (lf 16980549845) (lf 6493920524759159963662) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2617368583) (lf 17114833145) (lf 8707655927592038826022) (lf 2617368583)) (node (lf 3288686629) (lf 900827138058944536) (lf 3288686629) (lf 3288686629)) (node (lf 13758980235) (lf 9298059816646293913624) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1062972118612672548) (lf 7449927719) (lf 7449927719))) (node (node (lf 113259295359110) (lf 3260709) (lf 1062947375842558002) (lf 113259295359110)) (node (lf 8929061901273685835922) (lf 1008916280780783688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418185) (lf 9371783751342576058408) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727060930637) (lf 129756532932668) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14564139161) (lf 3490133) (lf 14564139161) (lf 14564139161)) (node (lf 16711622809) (lf 116559507521576) (lf 16711622809) (lf 16711622809)) (node (lf 1826967) (lf 7379562422871689527354) (lf 1826967) (lf 1826967)) (node (lf 16175194345) (lf 8707502790911056789516) (lf 16175194345) (lf 16175194345))) (node (node (lf 127005875314855) (lf 3473791) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 123159127523406) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 9372081013107238862932) (lf 16980353229) (lf 16980353229)) (node (lf 16577880247) (lf 7231916388498450808846) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40134926082057) (lf 16712081633) (lf 9002803834970951778346) (lf 40134926082057)) (node (lf 4093943821) (lf 1008913529518686238) (lf 4093943821) (lf 4093943821)) (node (lf 100344827939109294114897932) (lf 6862945487022662680606) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 122606955495466) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1243039678052057092) (lf 3277107) (lf 129755123646524) (lf 1243039678052057092)) (node (lf 31339772796967) (lf 1144030864524427348) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229322191048) (lf 9298167911833444024360) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1135037413930598604) (lf 1099000917779185732) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12550627467) (lf 3514795) (lf 12550627467) (lf 12550627467)) (node (lf 138001528610987) (lf 16912449582) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272277) (lf 9371873833230728282170) (lf 15101272277) (lf 15101272277)) (node (lf 7986896947) (lf 6789167508031340363788) (lf 7986896947) (lf 7986896947))) (node (node (lf 31338833174537) (lf 1597486) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 139654083887216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457315920) (lf 1004410478170505224) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16712114409) (lf 765693304540315668) (lf 16712114409) (lf 16712114409)))))) (node (node (node (node (node (lf 90117) (lf 9187586568371679461560) (lf 936830091722719252) (lf 90117)) (node (lf 57727649128485) (lf 12482723875) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217785703672605851654) (lf 711652307095502872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 950350790235832332) (lf 942181) (lf 942181))) (node (node (lf 9740205152083657170948) (lf 1144052860462170304) (lf 882798990016872490) (lf 9740205152083657170948)) (node (lf 11068532865974057385996) (lf 1144021518340046878) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 130305886871693) (lf 9150341752166807830558) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487820840) (lf 1004417077522071594) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1253525) (lf 3506487) (lf 1044949469739221052) (lf 1253525)) (node (lf 11437512781245968597014) (lf 1144037463741677664) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 696403) (lf 9372080988917983051816) (lf 696403) (lf 696403)) (node (lf 62129856897103) (lf 1062977070374420584) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1810581) (lf 3309923) (lf 1810581) (lf 1810581)) (node (lf 1126004372998078618) (lf 112162400469046) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711950553) (lf 9298239979323086733370) (lf 16711950553) (lf 16711950553)) (node (lf 16846315699) (lf 8560054939110678544396) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1597579) (lf 16846315707) (lf 8781415881189735350308) (lf 1597579)) (node (lf 128105521160359) (lf 14227767331) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 1116976278525034520) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 950352989393338382) (lf 1597603) (lf 1597603))) (node (node (lf 9597722763) (lf 3326217) (lf 9003074050948594499626) (lf 9597722763)) (node (lf 7583703087) (lf 1008913531129298998) (lf 7583703087) (lf 7583703087)) (node (lf 61028331806735) (lf 9150485867354883948574) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905372803241) (lf 1004417077924724784) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671562903) (lf 3506497) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558569) (lf 116558433779736) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470204565) (lf 7084387493895012302902) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192058063) (lf 6494001586253917896712) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1843359) (lf 3482023) (lf 1843359) (lf 1843359)) (node (lf 864796144299327646) (lf 138550948364346) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1827037) (lf 8855392024062220468288) (lf 1827037) (lf 1827037)) (node (lf 139104664576213) (lf 936825693676208140) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221568645) (lf 2089087) (lf 1098968476816998436) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 16912449603) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 9297996766251510611992) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 1004396186398179364) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750411) (lf 3490073) (lf 1098975073886765104) (lf 25840603750411)) (node (lf 1466419) (lf 1008913531800387648) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 1144006672784932904) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726091) (lf 1062965522885083192) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028832560988168) (lf 3457357) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16711622839) (lf 131951999451166) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038938879508502) (lf 9371873831031705026614) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129722695761) (lf 8707691939896383438856) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11342749829) (lf 3375485) (lf 11342749829) (lf 11342749829)) (node (lf 1581247) (lf 136352864600136) (lf 1581247) (lf 1581247)) (node (lf 6510321741) (lf 9372062992111659581512) (lf 6510321741) (lf 6510321741)) (node (lf 8121147447) (lf 8707601871202370748430) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13355786375) (lf 17114800353) (lf 1062940778772791334) (lf 13355786375)) (node (lf 2885984269) (lf 1116999920173121560) (lf 2885984269) (lf 2885984269)) (node (lf 59928820162635) (lf 9298113859841822457880) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577847527) (lf 1004403883113906214) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422724115) (lf 3260711) (lf 1062950674377441336) (lf 3422724115)) (node (lf 16443138213) (lf 927853686511222860) (lf 16443138213) (lf 16443138213)) (node (lf 12396716473473078755400) (lf 7600959370658021179432) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091627) (lf 134154579509308) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080595979) (lf 3539287) (lf 2080595979) (lf 2080595979)) (node (lf 33539064487963) (lf 139649252048936) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777753) (lf 9150449853951027707962) (lf 1777753) (lf 1777753)) (node (lf 132507057856721) (lf 6272631652368769122316) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1035920284480454790) (lf 10200834072) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115943859833552900) (lf 123159530176596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040479) (lf 9372063005305799114848) (lf 1040479) (lf 1040479)) (node (lf 2039929) (lf 828740400788733966) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389615723) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 12885426211) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503843527) (lf 7822131139562495524888) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 1004399483322499084) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 1135043461647171776) (lf 1071950177185005610) (lf 92919001325701)) (node (lf 26941189316623) (lf 107214597963822) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 918821190502826014) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205353373736) (lf 1071979318270083114) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1220741) (lf 3309881) (lf 1062977062656868412) (lf 1220741)) (node (lf 101717107859607) (lf 1135043458626453624) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745107) (lf 1116998268757737518) (lf 1745107) (lf 1745107)) (node (lf 62129856700463) (lf 1099008065611399276) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1302559) (lf 3228009) (lf 1302559) (lf 1302559)) (node (lf 4362575931) (lf 131953610063926) (lf 4362575931) (lf 4362575931)) (node (lf 9150593986187708924056) (lf 8265042170506912530496) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 66528306159701) (lf 792710504258076684) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 872488965) (lf 68727732084845) (lf 7674638258362913259556) (lf 872488965)) (node (lf 128104984289445) (lf 15033172003) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485861384) (lf 7379517368183718068248) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852597349) (lf 122608298344462) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403045515) (lf 3211535) (lf 855785096081768496) (lf 10403045515)) (node (lf 4362477609) (lf 864793393975787578) (lf 4362477609) (lf 4362477609)) (node (lf 100948774286038799349235726) (lf 8855392005370522796062) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579048063144) (lf 1062972119417978928) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12282159251) (lf 3195205) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 138548666662936) (lf 66524279136297) (lf 66524279136297)) (node (lf 9002984002601856041108) (lf 7379562420672666271798) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788374758) (lf 8707610875103090622472) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1843393) (lf 3277173) (lf 1843393) (lf 1843393)) (node (lf 1144019871287656606) (lf 113262583201856) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810587) (lf 9372026958916594040896) (lf 1810587) (lf 1810587)) (node (lf 139104933028053) (lf 1098955282677465100) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 11074183301) (lf 14093884496544902529118) (lf 8707908128071660404772) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 17046683715) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 8855301930079440338968) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 122606552842276) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3440927) (lf 7674728336952530599984) (lf 43433863667727)) (node (lf 11289920815357025861650) (lf 1144019869408149568) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523156041) (lf 8264961092519480180776) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943787) (lf 122608700391484) (lf 16040943787) (lf 16040943787))) (node (node (lf 12416393367) (lf 3539279) (lf 12416393367) (lf 12416393367)) (node (lf 136901614297257) (lf 11274666024) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023641) (lf 9371900852629469298742) (lf 2023641) (lf 2023641)) (node (lf 13577312605488510992464) (lf 1062924286098374664) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 30239724216359) (lf 3473789) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 116561923440716) (lf 1597507) (lf 1597507)) (node (lf 8389369933) (lf 9298276018015710412876) (lf 8389369933) (lf 8389369933)) (node (lf 8523800631) (lf 765690006005432334) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208417415) (lf 17114603713) (lf 792726996932493354) (lf 11208417415)) (node (lf 7315218445) (lf 1144021517937393688) (lf 7315218445) (lf 7315218445)) (node (lf 59928820162573) (lf 9298167903037351002136) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1062965521677123622) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 3309867) (lf 8560226100085774745656) (lf 7748434236364146507923)) (node (lf 16443023509) (lf 1117004870861127756) (lf 16443023509) (lf 16443023509)) (node (lf 123709085573321) (lf 8265060171711282511912) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057823949) (lf 129756533604460) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269907) (lf 3490139) (lf 1269907) (lf 1269907)) (node (lf 11585104750433446281242) (lf 13422362670) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 5973385241) (lf 7822320309438543102010) (lf 5973385241) (lf 5973385241)) (node (lf 132507057660081) (lf 855774098549407756) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 26940786663461) (lf 10940039198) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 139652204838996) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 9372081032898448162936) (lf 2089183) (lf 2089183)) (node (lf 66527500640313) (lf 1062927584633257998) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1335429) (lf 8523833403) (lf 6494019616045590200356) (lf 1335429)) (node (lf 97318121824421) (lf 13422362659) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 7084306412609045069848) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 122604942229516) (lf 1876131) (lf 1876131))) (node (node (lf 756688309476966532) (lf 3285391) (lf 1071961176328224810) (lf 756688309476966532)) (node (lf 61026049810471) (lf 116561319460910) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 8855256897381701435422) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835915945) (lf 1004403883784994864) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1237015) (lf 3506491) (lf 8560226106682844512324) (lf 1237015)) (node (lf 135802505322663) (lf 92369177608216) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1144024264971190318) (lf 1744981) (lf 1744981)) (node (lf 61029808201775) (lf 666607515668217864) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1288081172555022350) (lf 3359083) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1423205656265465914) (lf 105565599039546) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 761883) (lf 7822338327135587500096) (lf 761883) (lf 761883)) (node (lf 66528306045013) (lf 8560081960708442816524) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 2483134469) (lf 14020088513050675216444) (lf 828752495416639524) (lf 2483134469)) (node (lf 101716705222793) (lf 16107044899) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035269) (lf 8855256894083166552088) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 950352989795991572) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3195157) (lf 8781478938181588418608) (lf 13624500363)) (node (lf 11216124835161333678120) (lf 954870335869190202) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 131405666967755) (lf 9150666011339979096094) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150666052578913616040) (lf 116010422599730) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6715326495144419672198) (lf 3342661) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023577) (lf 100066161770526) (lf 66524816023577) (lf 66524816023577)) (node (lf 974937) (lf 9150449851752004452406) (lf 974937) (lf 974937)) (node (lf 1144045712696983758) (lf 6789194527430081380360) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 352291) (lf 3408249) (lf 352291) (lf 352291)) (node (lf 1441187618913452080) (lf 136352327729216) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2056403) (lf 8855355999663247949896) (lf 2056403) (lf 2056403)) (node (lf 16712114389) (lf 8707908114877520871436) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1006706695) (lf 17114783935) (lf 6789194543922755797030) (lf 1006706695)) (node (lf 128654337392778) (lf 878301993096364056) (lf 128654337392778) (lf 128654337392778)) (node (lf 5302214667) (lf 7822320290746845429784) (lf 5302214667) (lf 5302214667)) (node (lf 7449944167) (lf 1004417077119418404) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955787) (lf 3178789) (lf 8707908134668730171440) (lf 113810124955787)) (node (lf 12550824083) (lf 954873077803057187) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434569) (lf 8264979106917989695528) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 127557509644348) (lf 1941613) (lf 1941613))) (node (node (lf 14563877013) (lf 3391829) (lf 14563877013) (lf 14563877013)) (node (lf 16711688377) (lf 109962437656616) (lf 16711688377) (lf 16711688377)) (node (lf 1728663) (lf 9372026953419035902006) (lf 1728663) (lf 1728663)) (node (lf 16175194349) (lf 6272532573176966791180) (lf 16175194349) (lf 16175194349))) (node (node (lf 88859811120682653817520134) (lf 3383707) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 138552156323916) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 9150593983432754987092) (lf 14832804045) (lf 14832804045)) (node (lf 16712130791) (lf 9002776797980024717326) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 22541666164743) (lf 16980517089) (lf 8560081977201117233194) (lf 22541666164743)) (node (lf 4094042125) (lf 878304192522305566) (lf 4094042125) (lf 4094042125)) (node (lf 100344827885064449117683724) (lf 9372080980121890029592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500755017) (lf 950357389318963242) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1243006692703223812) (lf 3178801) (lf 9003074058645175894072) (lf 1243006692703223812)) (node (lf 134152365310100) (lf 1080980471888609364) (lf 134152365310100) (lf 134152365310100)) (node (lf 132505178579145) (lf 9150539916047970631720) (lf 132505178579145) (lf 132505178579145)) (node (lf 1135039063399416036) (lf 134155385421940) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10671579275) (lf 3440993) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276699) (lf 15033172014) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901705) (lf 9298059835337991585850) (lf 8120901705) (lf 8120901705)) (node (lf 16174948529) (lf 9002749775282748817420) (lf 16174948529) (lf 16174948529))) (node (node (lf 31339370061863) (lf 13087604776) (lf 31339370061863) (lf 31339370061863)) (node (lf 7822338331541218279556) (lf 139653010145376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 1004399483054063624) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496543862660726840) (lf 8781713106670514438158) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1335431) (lf 16980598971) (lf 7231889378995314442276) (lf 1335431)) (node (lf 101716705222823) (lf 13690830915) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259986953) (lf 837753097467314200) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 1044951121422778380) (lf 1990891) (lf 1990891))) (node (node (lf 900812294652502148) (lf 3547567) (lf 8781532978078582079530) (lf 900812294652502148)) (node (lf 11142328842871013457934) (lf 139651063988270) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8707854109071898132620) (lf 8855274911780210950174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789388457) (lf 122608298623024) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2080563207) (lf 3375425) (lf 9003074065242245660740) (lf 2080563207)) (node (lf 9076626847213796245654) (lf 105563317338136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 1117005965339246638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110620845065368920025317422) (lf 6789140484234552836104) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 105014032031887) (lf 3285391) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911309471) (lf 116560715481146) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007691) (lf 9371864829330008408128) (lf 1007691) (lf 1007691)) (node (lf 13724936101522781798484) (lf 828739301277106188) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 4630814725) (lf 16980599021) (lf 936838887815741476) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 16644333688) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119311039013001) (lf 7084387477402337886232) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 122608298393620) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758472331) (lf 3277079) (lf 936845484885508144) (lf 13758472331)) (node (lf 16107577512) (lf 900825489529700416) (lf 16107577512) (lf 16107577512)) (node (lf 113813078204559) (lf 900812289283047464) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960491) (lf 116011228921912) (lf 7449960491) (lf 7449960491))) (node (node (lf 31337759285257) (lf 3457353) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511308769138242289688) (lf 112160789856286) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 778263) (lf 9150485880549023481910) (lf 778263) (lf 778263)) (node (lf 62129856946225) (lf 801715504489578504) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1400995) (lf 3506553) (lf 1400995) (lf 1400995)) (node (lf 1441187618913452080) (lf 113263120072776) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2056347) (lf 9371900862525073948744) (lf 2056347) (lf 2056347)) (node (lf 16443547861) (lf 666610814203101198) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4765048839) (lf 17114833137) (lf 828753594928267302) (lf 4765048839)) (node (lf 4094042155) (lf 918841536568459288) (lf 4094042155) (lf 4094042155)) (node (lf 15772278987) (lf 9150503878454858579992) (lf 15772278987) (lf 15772278987)) (node (lf 6912794663) (lf 1099000915631702052) (lf 6912794663) (lf 6912794663))) (node (node (lf 113260302033034) (lf 3309861) (lf 1062953977610338354) (lf 113260302033034)) (node (lf 12416606373) (lf 1080973874818842696) (lf 12416606373) (lf 12416606373)) (node (lf 62128917192781) (lf 8855301938875533361192) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389533805) (lf 129749620613180) (lf 8389533805) (lf 8389533805))) (node (node (lf 119309428007049) (lf 3539285) (lf 119309428007049) (lf 119309428007049)) (node (lf 136901614182553) (lf 123156577386536) (lf 136901614182553) (lf 136901614182553)) (node (lf 2023623) (lf 7527136375461634375738) (lf 2023623) (lf 2023623)) (node (lf 132507192074449) (lf 6272559594774731063308) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 127004935774343) (lf 3506559) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412161093) (lf 131955220676686) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810637) (lf 9150666047623862812768) (lf 1810637) (lf 1810637)) (node (lf 17114783975) (lf 8707655914397899292686) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9740061028098481635332) (lf 16712081601) (lf 828755793951522858) (lf 9740061028098481635332)) (node (lf 7315365925) (lf 1080971123556745246) (lf 7315365925) (lf 7315365925)) (node (lf 114912724082885) (lf 7379454321087469649950) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 116011228807210) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1243039678253408260) (lf 3309875) (lf 134153170223164) (lf 1243039678253408260)) (node (lf 11437233557518980268054) (lf 1144030866671910996) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1080978823360118984) (lf 9150666016837537234984) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1135039063399366860) (lf 1062965524495695952) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1269909) (lf 3539297) (lf 1269909) (lf 1269909)) (node (lf 102816351084699) (lf 17046683694) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 8855392020763685584954) (lf 14564368585) (lf 14564368585)) (node (lf 16577896691) (lf 765688906493804556) (lf 16577896691) (lf 16577896691))) (node (node (lf 57728185999399) (lf 12214255651) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 1843417) (lf 1044957718224109576) (lf 1843417) (lf 1843417)) (node (lf 16712114393) (lf 792714902304587796) (lf 16712114393) (lf 16712114393)))))) (node (node (node (node (node (lf 90119) (lf 2056315) (lf 1044916484390223892) (lf 90119)) (node (lf 31338833158153) (lf 12483584058) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893181639) (lf 6862900447727854010392) (lf 13893181639) (lf 13893181639)) (node (lf 942183) (lf 950352989259120652) (lf 942183) (lf 942183))) (node (node (lf 92919001325703) (lf 1144052860462039232) (lf 936842186350624810) (lf 92919001325703)) (node (lf 26941189349415) (lf 878304193193394216) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301381) (lf 9297915704756752678942) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 1044951123436044330) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14295441557) (lf 3178809) (lf 1062963868517138492) (lf 14295441557)) (node (lf 105015777091763) (lf 1117024662070427760) (lf 105015777091763) (lf 105015777091763)) (node (lf 680003) (lf 837769590141796398) (lf 680003) (lf 680003)) (node (lf 62129856897071) (lf 1071984268823871592) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1810573) (lf 3342691) (lf 1810573) (lf 1810573)) (node (lf 1126004372998013082) (lf 113261912113206) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711885001) (lf 9372026955618059157562) (lf 16711885001) (lf 16711885001)) (node (lf 9224480056519836713138) (lf 8707628891700623392780) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 16846250171) (lf 6789194542823244169252) (lf 1597587)) (node (lf 128104447402121) (lf 14228414548) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 1134990677302951960) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 950356287928270862) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3195149) (lf 801737494722134064) (lf 10403029131)) (node (lf 35737416622121) (lf 1135014320695902262) (lf 35737416622121) (lf 35737416622121)) (node (lf 43435743043599) (lf 9298059819944828796958) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789159081) (lf 1044951123838697520) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10268893319) (lf 3522881) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 123155503644696) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 8855274924974350483510) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735759) (lf 6789149491433807593480) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12953313433) (lf 3506545) (lf 12953313433) (lf 12953313433)) (node (lf 1144019871287689398) (lf 139650460008506) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1810643) (lf 9371900858127027437632) (lf 1810643) (lf 1810643)) (node (lf 16980549875) (lf 1044912086343712780) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 10000375941) (lf 1720444884832141406) (lf 1062953976670814244) (lf 10000375941)) (node (lf 8560118009301034107016) (lf 16913031292) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262138234951729288) (lf 9371783742546483036184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 950356289404665892) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789794827) (lf 3522841) (lf 1044939578966605872) (lf 43432789794827)) (node (lf 11289668611578869858322) (lf 1116999922857476160) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8781650092566125265038) (lf 6863008542915004121128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726059) (lf 14161526844) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028832560971784) (lf 3490125) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719529) (lf 136350046027806) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777875) (lf 8265096208204882935862) (lf 1777875) (lf 1777875)) (node (lf 62129722695729) (lf 882780298319200264) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15369314469) (lf 3391869) (lf 15369314469) (lf 15369314469)) (node (lf 12953526449) (lf 138551887888456) (lf 12953526449) (lf 12953526449)) (node (lf 8389402717) (lf 9372081006510169096264) (lf 8389402717) (lf 8389402717)) (node (lf 8523800691) (lf 747675607495917582) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 10134610055) (lf 17114800321) (lf 1098969576328626214) (lf 10134610055)) (node (lf 7315218469) (lf 1134990677302861848) (lf 7315218469) (lf 7315218469)) (node (lf 59928551710789) (lf 9371900836136794882072) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 116009617293350) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3309863) (lf 1071957873766400056) (lf 10134659219)) (node (lf 16443138197) (lf 954875284275494988) (lf 16443138197) (lf 16443138197)) (node (lf 114912858317001) (lf 7822320299542938452008) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057873101) (lf 122608701390916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3959676955) (lf 3359067) (lf 3959676955) (lf 3959676955)) (node (lf 67624059232307) (lf 12214255662) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510288981) (lf 9298023806540972556346) (lf 6510288981) (lf 6510288981)) (node (lf 132507057856689) (lf 6493992581253686394892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8486322021408760414342) (lf 10939990040) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 131955623329876) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 9372081019704308629600) (lf 778271) (lf 778271)) (node (lf 66528440393833) (lf 855785093800067086) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1106053) (lf 8389615675) (lf 6789149506826970382372) (lf 1106053)) (node (lf 57728186064937) (lf 12886237248) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893165191) (lf 8855148807692109463576) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 950357387305697292) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3162371) (lf 1098971775351881770) (lf 110511187370117)) (node (lf 61026184060967) (lf 109955994992675) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 954849988058660894) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 1098994318964588586) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14295408773) (lf 3359035) (lf 1071984262045827132) (lf 14295408773)) (node (lf 135802102669479) (lf 1144050657881211000) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728707) (lf 927851479636181038) (lf 1728707) (lf 1728707)) (node (lf 69826438324303) (lf 1099008066416705644) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10551960965571011592206) (lf 3260777) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 68723839311931) (lf 136351656640566) (lf 68723839311931) (lf 68723839311931)) (node (lf 761939) (lf 8855337980866691924032) (lf 761939) (lf 761939)) (node (lf 68727329415253) (lf 855780695619272716) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409359877) (lf 68727329366077) (lf 8560081973902582349860) (lf 1409359877)) (node (lf 101716168319113) (lf 15033720928) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 7527091320773662916632) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 1062965520066510862) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3244303) (lf 7674674293757002055728) (lf 11476787339)) (node (lf 7583703081) (lf 878307492936286266) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929465358) (lf 8855446048566051340318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855486620552901755048) (lf 1071972721602969648) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671546503) (lf 3227973) (lf 10671546503) (lf 10671546503)) (node (lf 66524279136281) (lf 139648178307096) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003002017000365523092) (lf 7527136373262611120182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1080995317913796814) (lf 6494019600652427411464) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 123158188507288) (lf 3309941) (lf 123158188507288) (lf 123158188507288)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 2056415) (lf 9372062987713613070400) (lf 2056415) (lf 2056415)) (node (lf 16980582645) (lf 1062953975060201484) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 13221666949) (lf 17114816759) (lf 8781713118765142343716) (lf 13221666949)) (node (lf 129205167022219) (lf 17047249022) (lf 129205167022219) (lf 129205167022219)) (node (lf 5302231115) (lf 9150449835259330035736) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 122608298524708) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593105863866925062) (lf 3473695) (lf 8707746005082144538672) (lf 9961593105863866925062)) (node (lf 12550856883) (lf 1144021520621748288) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412365) (lf 9150404808059149271080) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250155) (lf 114354779979836) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715094462601) (lf 3211601) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297241) (lf 100066832859176) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777815) (lf 8855446061760190873654) (lf 1777815) (lf 1777815)) (node (lf 13577312605488510795824) (lf 1098953083654209544) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 56628540203047) (lf 3506557) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 123158993305676) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 8855392031758801862734) (lf 15101305045) (lf 15101305045)) (node (lf 7986798647) (lf 855777397218557966) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13356032135) (lf 16980582641) (lf 855780697632538666) (lf 13356032135)) (node (lf 4094042149) (lf 107212987285534) (lf 4094042149) (lf 4094042149)) (node (lf 59928551661581) (lf 9298239960631389061144) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1098994318696153126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3457325) (lf 8707800052675719594040) (lf 1220629)) (node (lf 101167016476820) (lf 1135019269370642508) (lf 101167016476820) (lf 101167016476820)) (node (lf 132505178595529) (lf 9150503887250951602216) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104396091597) (lf 129757338910828) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1269899) (lf 3318163) (lf 1269899) (lf 1269899)) (node (lf 11585104750433446215706) (lf 13690830894) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6510288969) (lf 8265042167208377647162) (lf 6510288969) (lf 6510288969)) (node (lf 16175145169) (lf 7674584201973245181964) (lf 16175145169) (lf 16175145169))) (node (node (lf 31338833174565) (lf 10603749406) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 131956428636256) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 1004392885984198664) (lf 1826975) (lf 1826975)) (node (lf 13872496543863466164312) (lf 1071934784022216718) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1597573) (lf 17114833147) (lf 6789167521225479897124) (lf 1597573)) (node (lf 101716168335525) (lf 13423108168) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 7822176175558769311768) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 122608298328076) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3293443) (lf 1098982774092496938) (lf 900803497552822404)) (node (lf 61026049810447) (lf 123158389325870) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 7379535385880762466334) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608430249) (lf 116010288382000) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080579607) (lf 3522875) (lf 8707800059272789360708) (lf 2080579607)) (node (lf 7010591510958326464662) (lf 10200924184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 1117004865827602478) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438094895) (lf 6125057697579801018376) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671579279) (lf 3195245) (lf 10671579279) (lf 10671579279)) (node (lf 106115691405495) (lf 109963645616186) (lf 106115691405495) (lf 106115691405495)) (node (lf 680011) (lf 8265060184905422045248) (lf 680011) (lf 680011)) (node (lf 68727329300565) (lf 8707655913298387664908) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630618117) (lf 14020088513050138345532) (lf 8560118002699601379364) (lf 4630618117)) (node (lf 128105521225897) (lf 16107462768) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455598217) (lf 9150404799263056248856) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 950356288330924052) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3277077) (lf 9002839867066505691184) (lf 7453250302387237781643)) (node (lf 132504104607913) (lf 1008913531397734458) (lf 132504104607913) (lf 132504104607913)) (node (lf 114912858300559) (lf 9298239963929923944478) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925227) (lf 950373882530496562) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3211591) (lf 1253401) (lf 1253401)) (node (lf 66524279021593) (lf 102265185058846) (lf 66524279021593) (lf 66524279021593)) (node (lf 729111) (lf 9298023804341949300790) (lf 729111) (lf 729111)) (node (lf 1974385) (lf 792708305234821128) (lf 1974385) (lf 1974385))) (node (node (lf 417827) (lf 3424633) (lf 417827) (lf 417827)) (node (lf 175926223011896) (lf 138551351017536) (lf 175926223011896) (lf 175926223011896)) (node (lf 1728667) (lf 8265096218100487585864) (lf 1728667) (lf 1728667)) (node (lf 139104664461525) (lf 9003074034455920082956) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2617319431) (lf 17114718399) (lf 792724797909237798) (lf 2617319431)) (node (lf 1053944578863022218) (lf 878304192119652376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893214411) (lf 8855337958876459368472) (lf 13893214411) (lf 13893214411)) (node (lf 7047274567) (lf 1044957720103157796) (lf 7047274567) (lf 7047274567))) (node (node (lf 113810124955783) (lf 3195173) (lf 9003074054247129382960) (lf 113810124955783)) (node (lf 16308986035) (lf 954873077803057219) (lf 16308986035) (lf 16308986035)) (node (lf 62128917192783) (lf 9150422822457658785832) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930667) (lf 127558314950716) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12416393353) (lf 3424597) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 112161460944936) (lf 12416524441) (lf 12416524441)) (node (lf 1827015) (lf 9298276005921082507318) (lf 1827015) (lf 1827015)) (node (lf 132507192107217) (lf 6493893502061884063756) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88859811120685952352403462) (lf 3408255) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 139651667968076) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 9150666041026793046100) (lf 16980353237) (lf 16980353237)) (node (lf 16712130743) (lf 792711603769704462) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 40133852209159) (lf 16980517057) (lf 8707655929791062081578) (lf 40133852209159)) (node (lf 7315365937) (lf 900827138461597726) (lf 7315365937) (lf 7315365937)) (node (lf 100344827939109294114947084) (lf 756691601904173086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642341) (lf 950360687853895722) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1243039678253408274) (lf 3162419) (lf 107764890763324) (lf 1243039678253408274)) (node (lf 134152767963284) (lf 1117009268907638868) (lf 134152767963284) (lf 134152767963284)) (node (lf 132506252353741) (lf 9371900844932887904296) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080994218402152652) (lf 950373883738456132) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12550660251) (lf 3473761) (lf 12550660251) (lf 12550660251)) (node (lf 138001528610995) (lf 16107044910) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973286937) (lf 8265069188806141919290) (lf 5973286937) (lf 5973286937)) (node (lf 8892402629997261095088) (lf 747674507984289804) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 26940786663433) (lf 376867) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 136355548954736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 116007604027400) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496542763149099064) (lf 747678906030800916) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1597575) (lf 17114816755) (lf 7674611236765148987428) (lf 1597575)) (node (lf 97318121824393) (lf 13691805772) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874309) (lf 864774695634190360) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 1062965519932293132) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3178761) (lf 8707800044979138199594) (lf 1138699)) (node (lf 11142328842871013425166) (lf 900827140072210486) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8707854107422429315212) (lf 9297996769550045495326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835899561) (lf 950367285326413872) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3691241495) (lf 3408193) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 109961363914776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 1080980466318344238) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735787) (lf 738665109706276872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8191210140077751713934) (lf 3342703) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866551) (lf 123157785346106) (lf 140200551866551) (lf 140200551866551)) (node (lf 614427) (lf 8265069192104676802624) (lf 614427) (lf 614427)) (node (lf 13724936103172250566740) (lf 8707691942095406694412) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 9463472261) (lf 16980549869) (lf 1044925280483246116) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 16643981379) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035209) (lf 7379535382582227583000) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 1062965520469164052) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758472325) (lf 3375385) (lf 1044931877553012784) (lf 13758472325)) (node (lf 16107700401) (lf 900827140743299136) (lf 16107700401) (lf 16107700401)) (node (lf 131405532717199) (lf 927833887449923624) (lf 131405532717199) (lf 131405532717199)) (node (lf 109412288176133265261412394) (lf 122608298688568) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10330428896601853558792) (lf 3375437) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526455) (lf 113260301500446) (lf 12953526455) (lf 12953526455)) (node (lf 974919) (lf 9298059833138968330294) (lf 974919) (lf 974919)) (node (lf 62129856913489) (lf 828737102253850632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1466531) (lf 3539321) (lf 1466531) (lf 1466531)) (node (lf 12953575609) (lf 116561655005256) (lf 12953575609) (lf 12953575609)) (node (lf 9224371956932425629850) (lf 9150666034429723279432) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040563618513108) (lf 6125057700878335901710) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 9597689991) (lf 17114833121) (lf 8560118003799113007142) (lf 9597689991)) (node (lf 3288686605) (lf 954870333587488792) (lf 3288686605) (lf 3288686605)) (node (lf 13893197963) (lf 9298077831044803428376) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 950352991003951142) (lf 16040927463) (lf 16040927463))) (node (node (lf 113260302033030) (lf 3326245) (lf 104465953161272) (lf 113260302033030)) (node (lf 12416606357) (lf 1117002671837872200) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192777) (lf 9150449844055423057960) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194637) (lf 129757338239036) (lf 7584194637) (lf 7584194637))) (node (node (lf 7969822186296669536392) (lf 3359063) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9150449853405433495704) (lf 131952670539816) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1630359) (lf 7600923351756606799930) (lf 1630359) (lf 1630359)) (node (lf 16175194321) (lf 6493920523659648335884) (lf 16175194321) (lf 16175194321))) (node (node (lf 127005875298439) (lf 3539327) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412128261) (lf 136353267253326) (lf 46734412128261) (lf 46734412128261)) (node (lf 2072797) (lf 9298240000213807661152) (lf 2072797) (lf 2072797)) (node (lf 17114783927) (lf 8781442890692871716878) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9740205152082650513412) (lf 16711950529) (lf 855785095679115306) (lf 9740205152082650513412)) (node (lf 7315169293) (lf 1116999920575774750) (lf 7315169293) (lf 7315169293)) (node (lf 114912724082829) (lf 7600815249972386922526) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 122608298573866) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10268876947) (lf 3326259) (lf 936856480001851452) (lf 10268876947)) (node (lf 11437512781245968695334) (lf 1080987068958376032) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1080987069898670284) (lf 9372026945722454507560) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1957999) (lf 1062972121565462608) (lf 1957999) (lf 1957999))) (node (node (lf 1269901) (lf 3162467) (lf 1269901) (lf 1269901)) (node (lf 138001260109995) (lf 102266795671606) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885013) (lf 8855446063959214129210) (lf 16711885013) (lf 16711885013)) (node (lf 16846332147) (lf 855777397084340236) (lf 16846332147) (lf 16846332147))) (node (node (lf 57727112241161) (lf 12215148598) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 139654620758136) (lf 5302198343) (lf 5302198343)) (node (lf 1843409) (lf 1062965519663857672) (lf 1843409) (lf 1843409)) (node (lf 16712114361) (lf 8707655917696434176020) (lf 16712114361) (lf 16712114361)))))) (node (node (node (node (node (lf 155655) (lf 8523849851) (lf 1062930883168141332) (lf 155655)) (node (lf 57728185999397) (lf 12482797626) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503794375) (lf 7379409281792660979736) (lf 15503794375) (lf 15503794375)) (node (lf 942187) (lf 1004396184787566604) (lf 942187) (lf 942187))) (node (node (lf 110511187370119) (lf 1144052859925168320) (lf 1044928579018129450) (lf 110511187370119)) (node (lf 26941189349391) (lf 878307491728326696) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 9371702681051725103134) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751456828358694338600) (lf 1062965521945559082) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10268876933) (lf 3211577) (lf 1071971067906097212) (lf 10268876933)) (node (lf 101717107957927) (lf 1135039060579942512) (lf 101717107957927) (lf 101717107957927)) (node (lf 942163) (lf 900822184887795758) (lf 942163) (lf 942163)) (node (lf 69826572574799) (lf 1099005866588143720) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14832279693) (lf 3178857) (lf 14832279693) (lf 14832279693)) (node (lf 1126002723126591642) (lf 116560447045686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564270233) (lf 7600959383852160712768) (lf 14564270233) (lf 14564270233)) (node (lf 2007157) (lf 9002776796880513089548) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 9372081034555501134010) (lf 792723698397610020) (lf 7158066364012550996100)) (node (lf 101716705222821) (lf 14227767363) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135164195684672269221896) (lf 6863008534118911098904) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 116008006680590) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3244301) (lf 855781797546836016) (lf 11476770955)) (node (lf 62125695688745) (lf 1144014371850010678) (lf 62125695688745) (lf 62125695688745)) (node (lf 61028197523471) (lf 9150503881753393463326) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835670185) (lf 1044957720908464176) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12282175639) (lf 3547567) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023607) (lf 131951596797976) (lf 66524816023607) (lf 66524816023607)) (node (lf 8117540287063797563540) (lf 9297996782744185028662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203773485263) (lf 747672308961034248) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1581209) (lf 3178869) (lf 1581209) (lf 1581209)) (node (lf 9371810785588751548574) (lf 109964048269376) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810635) (lf 9150593972437638709312) (lf 1810635) (lf 1810635)) (node (lf 16443662549) (lf 1062926485121630220) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11074117765) (lf 1720444884832075870) (lf 8707745998485074772004) (lf 11074117765)) (node (lf 1400875) (lf 17046683683) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 7379562404179991855128) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 1004399484933111844) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750407) (lf 3359007) (lf 1062953977476120624) (lf 25840603750407)) (node (lf 11289920815357227327522) (lf 1135012670153392192) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092016033906830) (lf 7084369471799921393704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846282987) (lf 14966833212) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893333) (lf 3359055) (lf 10268893333) (lf 10268893333)) (node (lf 136902151184567) (lf 138549069316126) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827033) (lf 9150539923744552026166) (lf 1827033) (lf 1827033)) (node (lf 62129722499121) (lf 936823494652952584) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1026913085091496068) (lf 3416479) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1581241) (lf 139651399532616) (lf 1581241) (lf 1581241)) (node (lf 6241820749) (lf 9150512914241415659596) (lf 6241820749) (lf 6241820749)) (node (lf 7986896951) (lf 855775198195269646) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11208351879) (lf 17114734817) (lf 7674728331454972461094) (lf 11208351879)) (node (lf 4093992973) (lf 1134990677303123992) (lf 4093992973) (lf 4093992973)) (node (lf 59928820162629) (lf 8855446045267516456984) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 122608298541094) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3326247) (lf 1098979471933276216) (lf 12013707411)) (node (lf 12416491669) (lf 1008918479804039244) (lf 12416491669) (lf 12416491669)) (node (lf 123709085573325) (lf 8265042157312772997160) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127639757) (lf 116012436930640) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3959644179) (lf 3391835) (lf 3959644179) (lf 3959644179)) (node (lf 11584825526706189451290) (lf 12482723886) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 5973385289) (lf 9371810782835944980538) (lf 5973385289) (lf 5973385289)) (node (lf 16175177937) (lf 6789140486433576091660) (lf 16175177937) (lf 16175177937))) (node (node (lf 1035927981061849222) (lf 10201096216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 136353669906516) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 9372063014101892137072) (lf 1843423) (lf 1843423)) (node (lf 66528440393785) (lf 104463134588942) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1138821) (lf 8523833459) (lf 747687702123823140) (lf 1138821)) (node (lf 57727649128457) (lf 12885450816) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503777927) (lf 9297870665461944008728) (lf 15503777927) (lf 15503777927)) (node (lf 1990885) (lf 950360685840629772) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111941) (lf 3195139) (lf 1044939578563952682) (lf 110512261111941)) (node (lf 61026184060943) (lf 109964249595950) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793800333) (lf 1134993975837835294) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404841) (lf 950357389721616432) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1745045) (lf 3391803) (lf 1071986461069115452) (lf 1745045)) (node (lf 105015642841255) (lf 1144052856904466556) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 1117002666804314158) (lf 1990867) (lf 1990867)) (node (lf 69826438324271) (lf 6272523563778688778248) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1288081172555055126) (lf 3309929) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 8389107771) (lf 138550679928886) (lf 8389107771) (lf 8389107771)) (node (lf 761931) (lf 9298059838636526469184) (lf 761931) (lf 761931)) (node (lf 68727597867109) (lf 7231916387398939181068) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 2483101701) (lf 14020088513050675347548) (lf 8707655926492527198244) (lf 2483101701)) (node (lf 128105521160357) (lf 15033172035) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 7822239225953552613400) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258149) (lf 1071972719321268238) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3293455) (lf 8560118009296671146032) (lf 13624270987)) (node (lf 7583834161) (lf 900827140340645946) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929432590) (lf 9150593953745941037086) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150634525732254580904) (lf 1071979318672736304) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12282224791) (lf 3260741) (lf 12282224791) (lf 12282224791)) (node (lf 35737953443865) (lf 92369580261406) (lf 35737953443865) (lf 35737953443865)) (node (lf 729171) (lf 7822284278442500816950) (lf 729171) (lf 729171)) (node (lf 1144046262788374734) (lf 765686707470549000) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 303139) (lf 3252619) (lf 303139) (lf 303139)) (node (lf 35738222010417) (lf 123158187999296) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826971) (lf 9372081002112122585152) (lf 1826971) (lf 1826971)) (node (lf 136905641205973) (lf 8707745985290935238668) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13221798021) (lf 17114816751) (lf 765703200144965670) (lf 13221798021)) (node (lf 102266058326154) (lf 878288798956634136) (lf 102266058326154) (lf 102266058326154)) (node (lf 7181279307) (lf 9298023787849274884120) (lf 7181279307) (lf 7181279307)) (node (lf 9003074085041038983332) (lf 1004410480049553444) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961593105864873598986) (lf 3490079) (lf 8707800048277673082928) (lf 9961593105864873598986)) (node (lf 12282388627) (lf 918844288233209928) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434573) (lf 7084387486198430908456) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772246187) (lf 116012436029500) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876937) (lf 3293521) (lf 10268876937) (lf 10268876937)) (node (lf 12953526441) (lf 102265856147496) (lf 12953526441) (lf 12953526441)) (node (lf 1728711) (lf 9150593966940080570422) (lf 1728711) (lf 1728711)) (node (lf 13577312605488242360368) (lf 936853185225162760) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 88859811120685952419553314) (lf 3539325) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 131955086458956) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 9371900865823608832078) (lf 15101305037) (lf 15101305037)) (node (lf 16712130803) (lf 7231889366900686536718) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 7305658333200028598407) (lf 16980582625) (lf 7231916403891613597738) (lf 7305658333200028598407)) (node (lf 3288637453) (lf 819744752982736926) (lf 3288637453) (lf 3288637453)) (node (lf 100344827939109294114947140) (lf 9372026936926361485336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 950356289807319082) (lf 1908841) (lf 1908841))) (node (node (lf 46730922074131) (lf 3359023) (lf 8707908139066776682552) (lf 46730922074131)) (node (lf 134152768077988) (lf 1144026468625399884) (lf 134152768077988) (lf 134152768077988)) (node (lf 132506252353743) (lf 8855364989270316662824) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104127590605) (lf 130856045232238) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1532059) (lf 3375457) (lf 1532059) (lf 1532059)) (node (lf 11585104749883086422042) (lf 13825065006) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120967257) (lf 8855337977568157040698) (lf 8120967257) (lf 8120967257)) (node (lf 16175145137) (lf 8560027917512914272268) (lf 16175145137) (lf 16175145137))) (node (node (lf 22542605918217) (lf 13087522846) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 136354475212896) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 950352988990685192) (lf 1843297) (lf 1843297)) (node (lf 13872496543863466164280) (lf 1098956382189092878) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1138823) (lf 16980599027) (lf 765702100633337892) (lf 1138823)) (node (lf 92919941079177) (lf 13422362691) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 8264898033328603856920) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 950367282910494732) (lf 1990887) (lf 1990887))) (node (node (lf 900812293645844612) (lf 3318163) (lf 7674728333653995716650) (lf 900812293645844612)) (node (lf 61026049777679) (lf 136352529055790) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 7527109338470707314718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803301) (lf 122607358148656) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3691192343) (lf 3195197) (lf 8781587035567761784900) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 100065759117336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 1135019264605519918) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110621361578709332567834702) (lf 6272631650169745866760) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10671546511) (lf 3162479) (lf 10671546511) (lf 10671546511)) (node (lf 140200686117051) (lf 112162668904506) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007699) (lf 8855355995265201438784) (lf 1007699) (lf 1007699)) (node (lf 13724936103172250681444) (lf 9002803818478277361676) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 2483200005) (lf 14020088509751603462204) (lf 8707691955289546227748) (lf 2483200005)) (node (lf 128104984289417) (lf 16107044931) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502109321) (lf 9297978751853001097240) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 116008409333780) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3293461) (lf 104465416290352) (lf 1155085)) (node (lf 12886352040) (lf 1080971125435793466) (lf 12886352040) (lf 12886352040)) (node (lf 114912858267791) (lf 9372026940224896368670) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976939) (lf 1062965522482430002) (lf 7449976939) (lf 7449976939))) (node (node (lf 13745439023113) (lf 3408201) (lf 13745439023113) (lf 13745439023113)) (node (lf 11511308769138242404392) (lf 105563719991326) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 680007) (lf 9371810780636921724982) (lf 680007) (lf 680007)) (node (lf 62129856946281) (lf 8560081958509419560968) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351843) (lf 3449251) (lf 1351843) (lf 1351843)) (node (lf 175926223011888) (lf 139650862661696) (lf 175926223011888) (lf 175926223011888)) (node (lf 2056395) (lf 9150539933640156676168) (lf 2056395) (lf 2056395)) (node (lf 16980549861) (lf 6272559595874242691086) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4764803079) (lf 9408965512754617893054) (lf 8560081975002093977638) (lf 4764803079)) (node (lf 1053944578863022218) (lf 900809545872900120) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772262603) (lf 9150485864056349065240) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 1062965521542905892) (lf 7047274535) (lf 7047274535))) (node (node (lf 86871016292486) (lf 3227941) (lf 936846584397135922) (lf 86871016292486)) (node (lf 16308920467) (lf 954873085252239432) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 9297996775047603634216) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389501035) (lf 129749620514876) (lf 8389501035) (lf 8389501035))) (node (node (lf 14563877001) (lf 3473749) (lf 14563877001) (lf 14563877001)) (node (lf 16711622825) (lf 113260972589096) (lf 16711622825) (lf 16711622825)) (node (lf 2023647) (lf 9372080996614564446262) (lf 2023647) (lf 2023647)) (node (lf 132507192107185) (lf 639588116927201292) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100616656707719) (lf 3441023) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 116562057658446) (lf 1663171) (lf 1663171)) (node (lf 1810645) (lf 9372026969911710318676) (lf 1810645) (lf 1810645)) (node (lf 17114783987) (lf 855780695753490446) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 40133852209157) (lf 16980385985) (lf 8781442906086034505770) (lf 40133852209157)) (node (lf 7315267597) (lf 954870333990141982) (lf 7315267597) (lf 7315267597)) (node (lf 100344827939107644646129676) (lf 6715371534432717832222) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500738633) (lf 116009885728810) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182981044251920580612) (lf 3195187) (lf 127556100358204) (lf 10182981044251920580612)) (node (lf 1499191) (lf 1135023667417153620) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 9150593959243499175976) (lf 132506252353737) (lf 132506252353737)) (node (lf 1135039063399416012) (lf 1062965523690389572) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 12550627475) (lf 3490145) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 16643981358) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901657) (lf 8855364999165921312826) (lf 8120901657) (lf 8120901657)) (node (lf 7852679219) (lf 6494019602851450667020) (lf 7852679219) (lf 7852679219))) (node (node (lf 57727649128487) (lf 548910) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 138554572243056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348688) (lf 122608298295304) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712130805) (lf 6494019607249497178132) (lf 16712130805) (lf 16712130805))))) (node (node (node (node (lf 1204363) (lf 17114816747) (lf 8560054952304818077732) (lf 1204363)) (node (lf 128104984289447) (lf 13825065027) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 918817891967942680) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 1062972117002059788) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3211529) (lf 8707908131370195288106) (lf 1006739467)) (node (lf 1450033) (lf 918841538581725238) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 7822320294045380313118) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108474212521) (lf 1004410480854859824) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84022336846697872777953286) (lf 3440961) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 112160387203096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 1144030862041055278) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192090831) (lf 8560027915313891016712) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302681) (lf 3375473) (lf 1302681) (lf 1302681)) (node (lf 140200551866527) (lf 131953878499386) (lf 140200551866527) (lf 140200551866527)) (node (lf 1007643) (lf 9150512907644345892928) (lf 1007643) (lf 1007643)) (node (lf 139104933028083) (lf 104463000371212) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 10000343173) (lf 16980484317) (lf 1062939679261163556) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 16644595832) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 7822257240352062128152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 1004393987374891044) (lf 15638241477) (lf 15638241477))) (node (node (lf 112159649513604) (lf 3408153) (lf 1062946276330930224) (lf 112159649513604)) (node (lf 131954281685160) (lf 918841539252813888) (lf 131954281685160) (lf 131954281685160)) (node (lf 8781650092566125297862) (lf 1080956277062221864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960235) (lf 950367285863284792) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573011789929414664) (lf 3391821) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639145) (lf 116558836432926) (lf 12416639145) (lf 12416639145)) (node (lf 581655) (lf 9298077847537477845046) (lf 581655) (lf 581655)) (node (lf 62129856913457) (lf 7231952413996934955016) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1351717) (lf 3187075) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 123158724870216) (lf 12953575601) (lf 12953575601)) (node (lf 1810525) (lf 9298239987019668127816) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 6272631653468280750094) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134560903) (lf 17114833089) (lf 8707691956389057855526) (lf 10134560903)) (node (lf 7315267627) (lf 1008913529116033048) (lf 7315267627) (lf 7315267627)) (node (lf 8634004080183119200394) (lf 8265096191712208519192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577798375) (lf 950356289538883622) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394254614662) (lf 3162407) (lf 882806686598266936) (lf 927828394254614662)) (node (lf 16443187379) (lf 1135017070347386952) (lf 16443187379) (lf 16443187379)) (node (lf 12396644407632502292552) (lf 9371810772940340330536) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8389501005) (lf 130856044576828) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269787) (lf 3424599) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 136350717116456) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 7822284280641524072506) (lf 2023575) (lf 2023575)) (node (lf 16175194289) (lf 666609714691473420) (lf 16175194289) (lf 16175194289))) (node (node (lf 819747502366670982) (lf 1335363) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681079912863791333380) (lf 138552290541646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 9372026976508780085344) (lf 794719) (lf 794719)) (node (lf 16577781943) (lf 9002803819577788989454) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 79791760605869319544422404) (lf 16175079617) (lf 8707691958588081111082) (lf 79791760605869319544422404)) (node (lf 7315365901) (lf 1134996726899245086) (lf 7315365901) (lf 7315365901)) (node (lf 130305886871749) (lf 8264898036627138740254) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500509225) (lf 950367284923760682) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220755) (lf 3359031) (lf 1044942872669356092) (lf 1220755)) (node (lf 11437512781245968695318) (lf 1117015865977405536) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1080987069898670280) (lf 9298275998224501112872) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856929871) (lf 1071972723750453328) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094669) (lf 3195235) (lf 10403094669) (lf 10403094669)) (node (lf 855786745484361882) (lf 105565330604086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368537) (lf 9150593969139103825978) (lf 14564368537) (lf 14564368537)) (node (lf 16443662515) (lf 7231889365801174908940) (lf 16443662515) (lf 16443662515))) (node (node (lf 31339370061861) (lf 12214362166) (lf 31339370061861) (lf 31339370061861)) (node (lf 6912860231) (lf 139654889193596) (lf 6912860231) (lf 6912860231)) (node (lf 843877) (lf 950349690724188172) (lf 843877) (lf 843877)) (node (lf 16712016057) (lf 828743699323617300) (lf 16712016057) (lf 16712016057)))))))
set_option maxRecDepth 524288 in
private def p41221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d293fc57324fb19e43f9522f8bc648ba2f8c56d09ba17c293dc50f0b7949e633086aca4ef447401352758216071a939c807242949964039265223d49c62ea8528a477246c49189d312f2231c4bb923b031d49be2f1896f12ee274c4bc890d13a2248c1b6884705120eda915d22b2425234649388d0920326dc480526d92e649ae4db88c0a4d31f4c3e78624a4cf174492851f5876a204c0b2891b13a647d2932d1312429498e0808026a3d347a40c751f7a3ee0ed2930c9c7138a20d292fc91b1246274c4bc88c712ee063c2c985f4a41f483c90a51e5a3ca274292ec725097d496e2ef81650be648ae4b789d3022a48aa916d22d118d207640f881d0c494966287881d0f09460e2859182919f233c8fb83b6a4af0a5486052558bd620841cf8856a4a7142c2e98528a4a3142c294524f87ca1492926c5c50bbe246c4b789c3076e17dc3a38834a497112c24e52498a161492923c97912ed49160828528a48744dc0a05241822a480a04dc4090ac1026604c800d013548fe19283b4a47b0c941dc523b8a6a17d291cc7a10f62189291bc2a9077148d6166837ea46720341c68832a4630b341c1522f8e12211a914c5e3245148b64e9896ea3eb178c8fa522b918e063a914c5f512de274c8fac8c713a247d2905c5e3241522fe2b58503117d19ae0c4866b05d9489e8909225876a488e4bb91f792f2248a4a9d1f712a548864039121242a487e4b7921d93a6274290dc7d5025e486616683430631485e4b79120a42b178c3e58844a42715c42fa5211908a483e4e889d312360ed2906c5e5241717148f091f9138a14cc4e389710be948263e591f8a40f10142235205938e2712901c5e502ca063a900c953138e24da8ffd14d224125564db8954a3fb140c2b2851b23f71a2c89051f98bc6201c8f08845138a47de4e389d4917f146c0a08953138e22fa8fac18f0a8221128f9c8330bea45368a689c4a3e30e748f7c2cd06311ea63cf87a90c4947b64bc88cea3d725dc4bc89baa3d30ed48f3c8c723cb274c48d51e3824e1f7418c51e1900e20ca8efc57b0bae149a8eec5d307ca149a8edc3330aee050a8ecc0a70df5475e03e88df91be26fc44e466b808e071a334c66b0cd215828eac6cb0e5546a60dc866b2351474e4dd88c392f2230a8e8c63b0d55473e05885bca39b16142b0449f8cce1b2c24f81e6a3971b048dc51c98d8a09428e3c661043e464a8e2c0af0976035c032856086e70dcc0cd83a2a3131d7c8c451c3916a266c46c51c18faa46fe2c286a7100546f60568252926325b449851bb930a234a8dcc483092616f28dbc407088d46d624085bc84af029c12b51b38812009a8d8c3cd0a2a0f828d7c1bd0c2a186c0f3801905b146b60de8017003e079c30b82d8a35715ec2b051a980da07924c5c9af1315469e35f86f2a34b05e40bb8026914b2704452488d911a002a8d1c06704a618540f351a182ee0e0a163c1b105f20b1a447c88f0015467e32386f2a33b1cfc34149a98d9a16f2479c9a913822622159c8f305650fe61e9849107f10f8e1e686350a2a0f8a8cdc48d08fe16f247ac9bf11e923160a1889b913623128ccc5b7093526b63cd80f9112e26b28cbc3d307f146560368560935724bc4cd89aaa327019c0f14985937e237a44cc609113226128c8c6c10d8616f2479c8df137e23ca0eec625004e077431280270fbe463e098831c91d32704474517d842606dc8c781c70c1618348be518f801a003c0f1861504a523e63628252858b038c1624893912623e28c6c16f0705462e47a89bf120946261e082b8a30f0f4c027864d07e946161e9804f0c9a0fda8c1c57d0a5522de1d682b6912f225c45b51818e6a0ae28bfc8e111ef270447b517d83c6127e00b82528933127c2d38498a2f7116424d5179a29e06228bbc57b125b175c29448a7914e26bc4965175836e013c32681c691af26bc46b51738d9e02cc12a46fb8d96094a37bc6f70c1a1bea8b8c1b300b20a440e840dd93a6231a06dc0db002e03728b7d17122de13642658bdaa2e345bc5e084cf17753046198832706663042614c32b066a30a28b7cbc9179e134c5dc516d80aa195c0e8516b8a8e15140b69169816616f28b3c77f0c7a1ef212bc6c504ad45963e087f322c70ee44dcc9b5136e247a49dc9b90d67268c49d46b18d66182c35851618ee60afa8afc1f703d63c7a8aec5e709ce115426051418bd245028adc6cb0e5945661b882d90c36095a8abc6cd04a543be8ab87490e8e43ba8abd0af0e8642c28aac38722a7209441186248893101c20481e6888711242a484428d93214c44446c78d921b1c2de51518b0e05728a7c16b02da009a345c9710d13271c4a945ff8d1617fc344514d938e25c28a5c44d08e145260db81b90481451e2f58561109a16f229dc5410a7621128a2c5e9080a115427284c0a287179c2759141880a131289fc4050bce13ac260513d9036210289dc455092944e67918f3303f63cda398c6cb04ad1cbe39886150e5d44de46389d3117944d62f2816510260644899c8452263233c4bc89da929b093c129816f0d9a1b3c2de4381925627044a6437f870216ec1bf512f8ca61aec38d512d825205c40ce512b8e4e0362894c6e70dde1892893c577065a1fc2892c73d0e72442a891c35502b944862ef85650b8217d288fc11d031d447605280a90b79) (q (ReplayFast.packedGroup 6 0x4c44dfc0630ac126de1f69248936b04ac01349af8bc24c9a4d1c5df24bd26762ef923a929b06ec4a6499b82ca4bc24cbc57124b526562e091fc932715bc9414991837a45624c1c4ed24b926060dd91a292ff06ec8e4449f8376127a4bcc3311851249e0fa915e858b06d4162484b83fa45b20c8c5e5032117e62ef85f8859306d416442cb836a0b2a0e8c1b103a107560d881d4839f06c40e7424b8366092a1efc3cd07bd0f861e683e089571784255451b8a06146a28bc5030a2d17de2ef85f6908b178c422418d8bca06320c9c5e50325211e2f188468963178c42544af8bc212c2256c5e1095d12a62f084a88383178425641af835e070248ac927122925864bc8960912325e4448400b935e002a4b1c9c112c5223e4e0888e9257270449549179382245a459c9c1116523564e088d492fb27044ca49439346250a476c9a311d922ee4db88ba92db26dc4da4935938e24d249fc9c7127d1af64e986bc92bf274c4af490d93a62432477c9d311dd246648c899c92d724644c84933923224ca4a7c96d129d22be4b688ae914325b4450411f9336047a484c99b121122d64cd88b492cf26fc4b3488d937e22324b4c9bf132d22a64df88a88d7b264c35e4609930218224b3c97d0c1125964c1860892c725fc30445a192d216824b0c96b0b41257e4b285a0926b259c2d0454392c6150a45dc95f0a8522464b08542880724d4201411f9176047a005c89100154cae3e092c79026059489941d38362074a2f8c5df0be1063e2f2818e8be7177c2f9524f8af6174c92748498bc62122893c7c3224d14962ea8524a3bf142c8ef43e380720f8a8dec1bb237947061a591c0a32706e48c951d983764762224c1b90891456e333915aa2af06ec8ab473183761cc21f8c3d307e10fde1e983f68f0b143c3c240eb8a2203aa0e3c1b7038d07960dc81e483cf06e40f3424f8376093a0f1c1b903c507860dc81e083bf06e40ef452d8a1614b2293c50b0a4d14ae285852a88bf0f5c22f43f387a60fca1fac3d307e913062f484c088230f5420842518376094212ac1bb04a9094e0dd8252898717a426144bf8bd212fa262c5e90989131e2f484c690af17ac42b42d9837a0b6292cc39b258d1f5e3eb925884af06ec12b51c78372471a8b9c1bb22e544b62f6912ca65316143508802833b17b40ce45298afa175c285810f0a514c9e0c6859d095514a63d98528918b15c44629120a64b115424d48c5918a25ea991d2930fe14c8601e80928f6b045c18145258a161ed429252af8bae142c08792aea63f17a42028560a63b1e1c401531b921e232298cc071262f0f6422053158a2a3ac24a2c979128925664ac89cca42719043564977a4021092460c5df242625dc4b98979136e26ec46092eb8aee0cd403c867f25d517d62ef85f4a6270cac3e187f0a62320b423b530f8b9e139c24a530d8bca04540c752e789a24b9a985d1e507714c260769250918f14d44635307a3ca0eca982c91b076d4c0e40c88170c4924e64db8938827b49b409e52fd8dd24bf2980c57502854bfe46089b7123e0ed2975d2eb02854bf63718624a553178c40992a8a5f71fcc4d889d193a6178c4e88844a5f347ac3f952f7a352158297ac813242948a691492f38a6a14cc899524b8da6492a978c56f102648a2977c32b25db1f0c3f952458afe491228cc5030a314a9e2f292a6918f17941dc891b123e274c4db88c7136a063c975c5410fe54ba619883b8a5cf0ff421452718afa49c2972c32305620ee2971c1b705dd4b361ed8424a4eb0bbc93a82f0a56b1f0419885e5022a15dc96692b4912b002c4b68894938b0e744e2522b8bca48aa922c7b924891bee0dd86faa5c304540a052df82f211642de511f8bca447a92ec40524b925664bc8958928f274c4a348f98bc61f0496f4145837623e209ec1450a6a04f296fc7090e9e212490e899ea5bb4a5c48d52db82824b66935891ea4e3142c938524f8a16493a8eec50b23b94b5e4bd92d5924a0eea4d0c9a31341271616689c48a4b0fa429252d38f6e2102968c2a5077149c63d5927091ff23fc4e992cf92360ee2922c50b0baa491289cd057042244e2478c92711e14b364e9891b136222f41dc87f3041e050a8f4c4ed2281478e2f291e8938b0d048f14317862e2712965c115076a479c90152c9a40a2472899c5e32265498e94f87f0a423178c90841118222498a963c5ed025e05d40ce52c58aba156c18c52c38baa2102960c4550b794afe17a830705e54af6410816f24614aee22585bca573206c91852b7817a0622945c50b0bae4a2a940c5df0b8a201c94052b5918e27440c7859f108919ae33582f10c960bb218bc9c713650c5618a855f062d44ce899818ea56716a42d58382a563140c3c8851aa55f1ee429452ad88aa1402955c38d07694aa63e09210a54f063c8f383b8a54b12e406d52a3a3ca0eda950c2cd06820bc2937c81324dd4a7e34489b2a53b1f048fc51f38bbe15bc2e291f2a2ef142c8bb490f938e243a94dc50307b6145a94cc03d017d4a5e4e988fea52b26cc3f85293a43a26c2948c3fd12bb274c4ae85428fb71f5c3ed8624a51f488c1dc492d8a1624b2946c59f24294a2e082857f0a514a263c387f0a50f1cfc3f94925924e24928fbc977071a47da942c9d91293268c4a452658bca4992941c5df0f86204c940c845243e) (ReplayFast.packedGroup 6 0x530483582791eed530e12c826f04da3deaa60c26104c63e2aa5dd4bb204e3d941339012a97752ec7b18273202d52fe12c827104da4222a5ec26104ca42faa5dc25d04b63da2072c0e5026552e68618f9704ce41e2a47d48f028152ce2b794b2a96f0454921930ca96b16442fa54b38ad215dc62f54b18b8e146a6e9c5c10a35318663085711ba552be49f8474a927524c2f954ad8f821f0c5c854ab822e0502a54c3db0a31529e4ac91e0a647201c9918844a94b1f043e18d4aa94747ac2f954a18f821f0c61c53d38f224f4aa4fc57712da49ac3f98541028152761c1915706fd511e0539446a937164c2c89132a93315a43c885c927a5525e20284ed088d477e0b7943687d750fc2fa410d87d604348ef5473a8e610faa4ac6ed2275524e4e8896ea92317643768494a91f49ac4b99120a91b1e443f8548b8b0a1a8421f54898e125174986535b8ace4d6aa43d205106552160568026930302b44c04347872a0d1aa41c6c5233d0d1e3ea834723de0b34401831505e20bbc02586410432071a9dbd3b7095952064098844a8ff0b54312547d8f0e25b4893547b814e094aa3cd12128ef4e8c4b7547589d2130aa39c043232d51c61eb85bca8df0bb4411946d8c961ef2a35d247224151a69969467a3d64482a32c3d9092d518e2e085f2a8c31c9425f545fa45a4482a2ed1311091516e17882f5059e070ca2cd435004d515e2de838528ab1b3c0598252a3df15342a5839523dd514e06e911ea8a3240c48091ed289f275c946544d82ea4ae2a25c165102648a2a24c7c10fe1511e3068252811f023c013544582de4ae234fc6950d3e1892a21c16f072a4ae2a20c6bf0c4950fe8f59126a87b259449883dea877003ca1a5439859a50de4108382a86b176c05d9178a867201c3e0882f0fda1cdc2585431866a19ec3fa542f8bb616f2a16c97324d625bc94b81170282050c076807105e2090c16181c90601472e22b85db092e12540be91caa857071c00681e2a8531ca43938624882310442b05427823a4b1aa12c9c3105d508e406895ea84322444dd541f823a49cc3e588bb13ad507632483f0a8370dac48ac915139d506646889bca82f491c2fa541592da1fc2a09c82110ad50469e88188a81f1324a06c55b088d502e20284bea813174c92985270f0e0f6497854078b3611d2a02c96d12724bc29e3c6d9278e11ba9f4c085024a4fa2a01c7cf0f09500602483f2a7ff02f401353fd8b72126a9fdc04927f319241fb53f78b82159426b83db26a94d769ae851aa7eb0fdc322849aa7e719fc977513b89d244ea9f8c39d10ad4fbe2a4855d02b94fb634e8624a6ff02f49bf53eb88aa131a9f4c58906b605729f3c64d232d45ee2ee86ed09e602ec8bd53e585da459c17a53e3929225d29f0c53f09554f7e266925aa7bb059488f53db8e0e12b40e0853f0b3a06329ecc40509f94dc69b89150a7af1afc37a53d580c208f29e9d2630a354f4602483f4a79f256441753cd814602fa9c1c4ed27054f2e49c8426a79311d49e3c59b105d4dc62c2855d0abe11149b88802a78b04bc3ee83a106314f0e2db849ca783010c04a53bf8af61ebc1f49248a77b1f741d08856a5134a2492853bb80ba02529dcc9d7022e22ea9dbc9491199026e032809aa76b4c0c2de53b3891602fa9d8c0b708f14ebe2bd810f23b94eae4a3921d27554eb63ec82d10f094eae25493a98b3612c29d3c59f10894e9688e80bea747037490e928da51a447a9d0c579255d4e7e312939d88b61c7c25f539b8e3e18924bec97d13114e6640393978f8212c29cad2152526449a9c9c17503394e4601f8094a71f00f424b53478c2e1ef2900c42b2402145a095c12b268d4dee05d937aa71b02b437d51d3a6f2474c89353178ad6140c08a85e50f86449c4d889b312ba1a241fd93170a2d4db69b69214a71700f405f801701294e2640993878f822112984c78726114e1636384bd08bd4bb619692eca707101426053818af64aba9bfc0bb004d4df61ed9360a6e31e1c9b8537b88b2125a9bcc117065a050a9bbc7c125014dd6341896313114c7698e882ea6e7190c379537187b2145a9b7c4570b7926d609889b4a6db276c9b5d1ed03254da602491970c8a1924420536781ba25bc2fa5365900e20ba9b1c78710814d862e0879122421a2e3458516a6bf487c2fa535d8d1225c42fa535b87b61464237894312ad4d662569357a50a211a9aac5190d124d4e4b885f292ef171c1ed89770a3125864b089da825304a401353518f824d3e4038844a69b15c42fc51a38b0a1a9c8d18444a69701c421353498cde200a9a3c2cf01d54d1632483f4a53f4a7c28b534388aa12fa94ac56b0f22172428d88bf0d12150494a53418f8615ac28187910b92449c4d889b312ba1a2420b8516a67f1134255533d8b821e442f9868b0a354cee09480ea913f227c296436586ca257a99cc89512c94cde20d895ca66b18fc1fa518f83ae463a978d2f10fd94cce36c874aa6630314997c88d11614cb63c89126a64f47ac2fc52f18a7a1092941c6790fe9497e06e896f0bf1497640d8382a4b71134254523b85c2086418d51fd88361fca8e4c2cd0629468e2ad8802a2db1c244244905911a24128afc807245d456631f83f0985307140e19196913f461c17a488f805a03bc03e888f113d274e202843e938f00fc02185269383))) (q (ReplayFast.packedGroup 6 0x56c612c8e4aaa27566c1d685e70ab217b42a3957d035a057401e9512ab1f3b7474b82711c9519ae2d785a32afa19aa786c64b038d31e67638c7903d2566c776cf0d1dda095c73e82611c9a470e02395189e1b09a413d8e7d1c9a029c12a80471dd318340e34cd98b5a168c755884104f6563a63cc3ad0bce17b47748ec71e1a31e466bc3550359334e6628e9a9993088c3ba4cc584ea096cad84c798bd6179c2f6854707220e2c6698cd919ae331463c92af28f23322786c3ad1dd2179c2f6834103593ba61d685e70ab217b42a381ad2afa04d40ae959d0aae15647638f0d043a08dc18e8ee9045238ec72682f505da00dc3bf82d90c5e03840d791c301e53c361c58b4e9df3189c31c86370c663be4786804907f156de053824eab6b1904ad9c047038d4b5e96b9120ab633bb412b8e7cab5f0c241d555ad8cc20782ad4d5a91c16384c1368e00ab5356a472382731c9556ae00b8252ab5309bc13c8e96ab4f198418481e0ab4b17ac2f388850d46221a8a5c5732295568e32082312b4155de2d685570bd6179c2d18547108255daad0c041038d3b06760827d04f23b72acfc2cd0755567674d8ebd075e3b1aaccd59911b5566e1d6957eab33228403d51d18c2a1bd2760ce4b04fe39626fdc2370ee20b023b2c765058137b66f68dfb040239526f6c2031bd93a4e22688072a6d39a63b091d09cc710f404b4e619cc63a4c73081fb1d4d398e7348e6303ee3b02734c1f3041a39a2acbce471be6082475355958cc20792ac9c6030591564603081e49bdb083c6f6558f85d2391aac6c5af0b5a48c2ac5c06103c5562603081deab0f0184ac2c66103c538feac295871c7e080c734558783ee07ac72a55859c8e3a9c0f88e60ab071d9c75155818e121c1c65e4cbf997e1c54677542780a601f2664ccd1199233d48ddc7cb284d399e8dd956c86cb3bc47338e9a86c70d8c1b2557f8b5e168c0c4957d8bce17b4abdc103035955e62d785ad0aae17ac2ac85ed07060c6c1d555698b82512aaacc0552ad1399e147828d1c565564733557790062212abac5eb0bda0ea2ab9c05503a555c639f956f8ca61a12ab6c059052e55a2ab5c3bf19cf17ac2f68ce7075555a632c81d099cf558c1d44ce38bd62dea670cce719c6133467055678b5e168c0c4556585d60622ab1c5af0b5a558aa31c56528c5558e1668386a45b48b40c9556196c62d6c5a68b5924422d82aafc96b11cd55765ab84cd16a9556e3339192aab317a42f680ad00ce037a17ec67b054e0cac85742fb85fa150417d555785de148c17648a7806a0f7c45380b8aaab01b403384c0aaa71b148de555180fa24cc451554f8e2a211aaa6c3fd09a212aaaa5c70b09aa0702aa4c57d0baa1eac92455478e46102c25f55458ba6115427486eb07da12529dac5d92769550e21c863f00860fdaaa0c56d09a217caa9fc56d0bf14eae2b683fd09a21c542fc93ab12dd54f6409922eaa7714c429f85f3245a063aa9cc5730cf25012a9bc4d50e0e54cc25885330a7a17cca9ad3e3095154ce4ec89db1292491c25485310be543b67c5902704fa42fa34ec69d10050b1e3bb82c6a15b43b4856874521d554c6362952f8c8e1bd2a96c1050a4d3c7ea969035202207e478f552daa5a07b41028f28aa5b3d040f7905caa5726844ba551182fa46e28a5c4d722953c8e791820303ee083c78a4f23aa2208240f88f22aa23544478c5529a06209e47cb5527aa4e421c81e82592179549ea93825b04da407aa93d02d04c241caa92d525207a3e9413790bcaa4b54947c9826d1edd549613c82732059545ea9295171ef609947b4551784d6545aa92cfa7207e098c8445523aa46099c13c9020aa473e141308f70aa4309ac8824195832a02ac06b551f838a1edc177551d891613f2a8dc14f012540a6814951b208a09d481c551b84da09c487c5029a052431c13d90b6aa33191c0e352f986564be2a8bc27d202d528ea5187f2aa2b1b2c1285513810a009aa88c1fd20154be62b7867b25f217d2a87cb2709b62c7a11cc43f04721102a86c56f0be9542e0e095098b1e17caa4bc6a5292d541e2e185f2aa0b170c26d85f281ab03540698026aa0706e40db823eaa03012c0278526a9ff175c92454fd8196064aa4dc11d0f8615bca4d932fa8ee17d2993c02d261a064c2cc816302c2014c45d80f9079e4cba984c96d24d64c2293ec56f09ba4c9c93e54fb836206d418054f98aee0502984c5772612449aa7bc59b09514c269848140a9eb25b44a052898f8615dc9ee81651196490c4b680ed251153ce3528446a9e3201c3f89293096153be33481e6a9db117401351dd8af64772a75c66f0fe553a602280490a4d539e4068832a9cb028c06c54e38ae217d29a9c1af0d0a25ac46e514b87b617048a5893f26a5524e4099492a9c316dc24a54df8a9a1574222545fa8be447aa33d467224d53763e59280a9b74c6c1b5535d8b824d72a6cc7cb05fd4cee8de838482e305c499d54d78d0a01f4a6ac8a1131d12e625c84fca9a711340e0412d8e0e2122094c12d0251373e2b4857318a5347e6e7870b1a3d5346a1087f2a523178494852638f22498aa67c6d9101a20d2a66c0710881498e9318516a997186c37a53b7a76e0632921c11d2486447aa64c7c32931531e40f8856a98b093ca5d54c38dbe20d2a60c7c30f82355aa5dd4bb2986) (q (ReplayFast.packedGroup 6 0x49ac44d921d123e26f44249287077153de38394f7108d572e403922892270dac489890f23da2754aba55c9919e0642a76c4c509861034a7653858be213744ba89a10ea13b0616681c503863b028d5c50b235502be2de80af270947c63ee91f0ab8f0bd4176877f0f7957160ba85ed103617642de55c387a6175cadfc10f0a4d56ee28683d50b121f442b054cf871a533aadcc5710ad62bc2ad8cae915da1b745834ae98dbe1b6c57455af82de0e5ca1b55a593aa5676902882eab37175ca89530f87a60f5c98745cd8af217349245597aa46545aac7c3d32a2555fe41385bc9d571e44755557d8bd25472abcc72b098d51fe00a86111e4708a40e349279e4651fc493901104023ca2abbc3d307aa161c222557582ca55ae42295678a82063aab1c1bf2a2e09eca91437786ee16f2a96c5eb0a1a0f549e7c7dd279d54762ee83d70a1a2b8e0b7881b0b792b462749490959f1324a239491159e133426b8ad0959f2b8c2688acea9230f4c1eb9490aa2715fca96548b902a17ac1eb850d0bba05a42de4943928625d2a3fcf231e6e40b40f79056a88f0f4c1ea948aa4eb08ac93a542b845656d29f6c5890a1a0f543ea93cf824e158299ec12f06394a2671f83869dfb0a8c83a4ef995de2b841ed8afa9de3029c12a4eed866653e2760c31503ae07648d2915307053aae2e493cf0a35274e27689d29d37173429343698a460fda1b3c3690b3e0d9a41bc69327d920c64188591106d396e36d874c9cb315bc99e4e4b865a4a22723d21f25e9390e2c8859f2455387e46889dd108d38560c082f499c7338c6f695a9014e05142d14ded9bda385473c826d1c85385612d95b09bdb3a5c72382611ce1339e31e87f90d5d335e0068017017d168eac785a304da09ec75545a39c8e09d472c43f9809219141fc455599c61554ad485a31d2e391c130827b1ce238fc75545a399c61554ad485a31c96096c13a8e431c7e39622d1cce30aaa56a413682592b1e38fc73c45558bce17b42aa8cd70b5e16b42f585ed0b46339cab183ab0709339e2d18ce32aea3b1c73e825b1d35168e67385a32b6e559a673c5550b46559c0e181b71bda029c67380270c3a094a673c5e70ab217b42a381ad19b302140ae45a385c2168c2d785ad070e3364aba8ec71c2a39f22d1c2eb0aaa339c4bf85a299cf155c2d682e105d61e142aa81c5036e16bc2f585ed0706168c362814500461894abc81d90755168e2d685a310825694abb4cd999c616bc2d6838719ce331674d8cc51d8d15562aa8cd905ce387c0e3860d04a6029cab34e1f8b46336417385af008e06222aac55519b333640e386470c961904abb4cd9808e012cab345559cb6155c2d682e905b61e142d78387036e338c2aa85eb0bce17b41d3830906863b044428cd92b721ba437187610ea6005470f4ec18bd6179c4444e699d0609847684e5b9d8e16bc2d68e7d070a3bb470ac2671c2938062f485e72a39338e6718e012ad617a42f680db1c55338e6718e011cb639f47348e4e9cb73804ab54ce39c0239a472d8ec10946338c3838b750ed21dcc77e8e8304d23b42760c66b0bd20f246844e698bd217ac3af872e9cb73804ab58ef09cab198410986412855393e14a8ef09c030f247004e1f8cda1892700c1bb0bce15642f685472afe06b4abe82b7014e0d540ae824f04a600f40428ded2b7533861278251001e3ba263ccec11c26380413d8e1e916f38fc1c2466b98f2393c67083ad0bd617b445b959d1caa567c3354e559cb6395430e8c790b5e16b47348ea784a60e1a734cce1116e567463c83ad0bd617b4acf4e5b99c222dcace959b075a029c6734e5598f2393c67083ad2afa37b4a894e4f8b5e16b4726c1bd03760e1a71fc0a7028922de63c8ce1075a566cabe85470ab2179c2f681ad02ba22dc11482ed059a06f46f685af0b5a17ac1d58385014e094c30e9512909706c44254cd98b5a168c42082e919b137e6071802d135b1ddc4d64ded8b5e156416980ea99c333841aa95be99c322dcae18ce099cb01840494ce19c7e33946708c79075a37e416f82cd06ba05541d68ded0cc216b42f585e70b46221473488409bdb37b4acb4e318c2a094a6fcc5af0b5a17ac2f695af0705339663c959b0b5e16b402382db038e511c1c34ce19c7e31e4acd83ad0aaa17ac2f385a30a8e22244428ce10e6a003401494e9007a01240228cd90ec220f43b3844705e60b340f2865119ca3be40d788dd12d638c46fc8ea704da3b526fccdf90d0938c6751826d1da137e6211841d1bf1339672d8e551c62393c7298515083a339271fcc792b360eb42aa85570bd6179c71f8013002a011c02295c31112221466c86e30ea61d8441e86e90cda51fc1794cd9ab1e393466c4e3f9c7e570e1ac95beab830ee48f28848ab7f0eb42f385ed0359560e4d183b89c7f38fc670d59b075a17ac2f38889110a56e4ac18ce12b1e393613a826d1cb13386acd85e90aaa179c2a38761107a1d9c37486ed1c9a3b5476892af07f233847654e4d98f2566c12d826d1c8639341b8818105e5560e2f485550bce151c74b8cd90ec21d9c37495830dda3a9c95783f91d3e338621f841d19c138fe1d685eb0bce0aac44488851d2e56e466c87611c7d56e616d82e705d256e263cc3ad0bd617b41d48c78ab7b06ec12a95bb8c3a009aadcc5ad0b46210417986e9038d) (ReplayFast.packedGroup 6 0x16c32d80f31166100ab2fd65f2cd321a4a4d8b2caccf4f74622565f8ade170c637932f12e625b4893964b0f2221d44348bfeac8b0ad4b22564b8ade0cb44b9926b25c24de43e1811d12de4a5ca7d80dd0bbe4c9ab22c34f28594f569ea82449337170cb22899b187d59262e18b191656266cb20c85f165958ce45b963308c22cccb2b886916922cd42b785c32cc158f6406965eac6722dcb25856f08c25904b1e96572c9259443e085c3163a58cc58c565190d22cb2b24c461067a58e4b2b8c6f12de4874b1b8c6f12de037423096572c92135c9208b94ac9321a4b28563dac922c5c3e0856f0b865974b1e85f2a7ab4f5404a5641ac964e04b2088692cce1184b2b856f0b8617d44b7921d2c6d599e59685c30ade17d44b780dd08c2595cb32d2411749598e0b5812aac835924b208b16acbb135c5c0564bacba592aafed5fd213d58de3e0938726a258dc4098c42acc34d7c9c4565f871e530ab2ec5c30ade17d44b7921d08c2595c434965b16924e2459a565b8b8615bc2fa896f243a596c3e0944b2c6e2c62b2dcb2d174a170c2b785f52cb325bc06e9240acaf0cf41ca964eacab2cb4b29d44b163159462e189971749593e0b782cd25660dfc17681892c9b029c02380bea6cb1e4436f9364ac8b1e44b22564bac9621a4a56564b970e592c2e1856f0bea25bc90e964d16662c5cb1b8b90ac9b217c5c7564b8b8615bc2fa89710f2248142e186df105e201cb24c869172122de45b81a11761591ea9d8424a7b311149ec8442916f22dc5d85645900e15bc2e185f512e24814b21c6df105d354e2e184d71aa558d69c083f9088522de0d388b6a2d31014af44ddf80c2025a232d2050d12172c2b487910a2e1194304468b89ae0f6c34585f2916f2d0c45b8bec9bbb130c26384050a01360e28585eb0bae25326a6c5eb104245a41c24d258dbe20c245bcd25116e2c9c41487e31102172c2b785f512de03749208d4c913f227c9284d518a0212fa6a6d2bd173d1196232882e9a4b22dc2e5856f0bea25cc935896f01ba17945938b8b14660454a3493790f860cb499392e0996f0cb4970489f8af6227a636c06103cd22de45b8cb5196e069c6364cb79bba31bc4b780dd252e487465b8d511a4a49046c14d259bba4af4b1f8de8996f04543e1832d29364f746f48d83072e32b68ef82c305fd326e8c3852c916f069c45b4c33836e0bb2606c4d7178122de6198cad0b8630342bb85f512de25cc90e896d24d622dc64d885f271232da649c5dd2a6221042dd88191de2062245bc8b72886324a45bc81b02de177408b832d224e53e43c380ed108206241e188b6986758d4692885f18653496b1a885f1a4a319c6ef4d259a4a206c0b781150f8259046a6832d28a20bfc16183c3070559063e08c6f2c7b25bc90e9636ac6b510c593811510be58d442f8c6f12de037490e963d2c7f1f04b1b563da4823612b1dc24906d9354e21084789a4b34946be8d4d2376217c6ef4d258b8631bc4b780dd1a4a217c6c293dd1aa534964cd949b1a4958e62ee810f0f72227ab1bce43108931be2e194e298cf2fe4a4d8b8a9867319c637949b186558d66ef932b1af958ce26b9492ac634b8493694e2a6c71b4c9b1562f8b3e0642b16c2a916f15776aee8c72ac571e44af15629822a4b1ab13c8412c4b54c417752cb871a4b2aae0c2a90f821c24ae056238e16534ab10d2c9076d587e006800f01ad58762c084eb240d231e0b288c72c2d4b7696e82feac27037490e9612ac37478c2cf9210a487045c0a09243117a167c90e9214ac330e2c965561782ca4a9ab0ac5fd219d501e2c8940693a31f041dc92a71236167c4e854af87724a9c48e85930b3a52bab09d3870b3e4c32b08d30b2711583e2fe9104a26f0454920913723b5583606e921d0322167c9c355bf8ba215e4adf560b8aee0ccc3f95165855e4592b04c5fd21c1581e23c8751128a269218bc317105d581626c8ba6ac0740bca5e9074ac031f0c3e08d36abff3aa4780873f1e113f467f58fc304c23f4286dd09121b60d8487c55fda0fe1fa485155fb87aa14342b055f9a9be30a66148244a53f15a494f55f7ab3615fc9a295e0abeb0b4caf755f39f2e14547ae55f18c1a185435755ef824203aaaf6c12500dd43d60de81b906353fee85c90c30a2a3fea800d00121ea145487d55eb881201baaf4c447088218fc8cb55e789b6133c5ec46098a06171c49a408391261822040c0810002020a3f7c7ef0a661fd2af2c70710924a14a6955e38b8e15a433c83db253f4a7c3fa542382ca508a755c5691d5529c617a82ed0efe0b62537ca6f14e2009a53fca7f1502009aaf0c1051259577e1c695daabbb4af461b55db8f82171c3c891f8abb3172c1ed9262abaf1e1cae9c5d12ba525662e5879107b648cc4ac8516abab17443c3879117d6574e2bc810f24a157462e394a8a5f31f0c97c50ada1de42b2a78c7c129e1474e2bb91d2a6fb15b49be54318aee50c29b6c11d26d925de2b38976a50715b4941551b807e546aae7c7cb22d952f612c94bc98c352cc63053618aca4d82a1cc39d28714bb62bb92eca6f315dc9bc4403879e100aaddc5eb2b750da632483689b9f15dc6e755cd815a093a8f7c33d23dd4dee2ed937aa57b0e7495e544d873651324c1c5eb13054d562b285c126a93a6e2bc8e9a8a4b15ec2925287917a)))) (q (q (ReplayFast.packedGroup 6 0x1f044d889bd01ba48744928849270e0ee4147962ead4f0ccc08a85770bca1f0440388452c26275c4ed89b1117a47b43f891db02821e4499356a58f82177408a85772c2626c445e87f102821e1c07694111081258640989612711588e26780cb2c455a8e0b685bca4b711344a3895f0a6e496ab50c5bb031156964da95a4ad3f0ccc965432b834e0caab4ec1e70816199c263569b8cd20792b4cc5b50ac155fe310861d07ae55faabcc61907aa18741eb9578ad2f003405f5695898e1d74260569381465a32b48c229103d5a3e2f28165101a1192b46c05d01ad0cae0d5832a91f32cb447c8b14ad170f6c5ca4c29886a10cc61453e7809e4f9ab42c3f307e2461c021863f04894bee3e0881325f50cae1e3832aac971b743a85645881a009a75dd29706050cae59296852c8a0cacb25816f0bba0f0c75d56898fe226c406e921d274e4c3275dc81b070a3aec75e9687a8aa16f2b42c32b2886592e195885f2c955a0eb3a8b9c86df06cc0da836eacdf028c06b566d80920622b34c3c7113d0cae1958bf0a823175c2969177272a50429a2d3d50112091244fc5d7021e227a879c1df03c201ac33450f18af2499c9a28e9aa16b43cc85a874521e1596e0bf85bcaca34874ae755a5881246aaa65c60f299511ce239858f08f15066893941927b94cd69499386865706acad2965b0655459e2199334865706ac19543eb8ad24ac2195c32b030256941f586d922ce59447da91112caf0f2413990d4aca30fac39a882908c21bda8b3c1810e6a20a423087e326ee30c417282eb22ce22041e191df04a158ce0b7882107095696087832a87d70eb40c583eaab2f1b1412a54238a9a152c18d90f52c65459e36f95969cb31df44134db588120224222432b83560caa6a2c05d0125317e40395a49863183430d87bc903f192cad9432b878e459c1d6818b08c61b6440f8db5105211843f1888107860f2461882f51cb205bc4109657070a508c19596510f22317c1968d44aca3435488881c30b4209cc7da4e59903e596c1d6818b08c61b648b384611b6a30c472c9110a847596c8795167878e1f8c40f88291b6a0eb40c5846311020f0c1e487e308c220a49bb86d928464af48ef82e322ce571c3058c6d2ca22d6a636c23d18da0912a11c7e308c220a49bb86d9284659a43f1864b0f7a186c1285669ab8e1834128565b8f222f8ab28c67b055a434ab24c6490092465a9bbd3772cfd207e0d5881eac8b0cb45c45425901a355ca1255a5ab4a4d426c1c5470b79207e1e387e3105236d444083ad0316118c23083c3079230c42eb850b1b0611842eb889f0db2508c40f818902da093a40fc5d70a1605f440f5423a18e2e74a1194a585c6436a40fc5eb22e6029c2de881f04a9508e1c794bf207d39661c78b9c986320a437b432b9cb230c41958c16a72b190c322852ca6ef183c30d86f09b0705bc4108d4d1b060e1272cc32d066a332a6dac3ad03161cd41f5c1ab07d5355e2f294228c7b15a42b98db487d722dc1f58463168218f4b364d4b889a133438a9533109133e620484468c7b18f440380ed021e2cfc72c8eab08ce4d8231ec8691691118e1f588b708c633e431e4d03899a541a67cc0ed2cd2311608e8c6f065a49b4a7c463d964a22dc1f584630c7a03b42bb832d10d2490c43a8de48c7b2c943e180ed065a52640878be288c70fac45b8cf90c7a2c5c45b83eb19f218f42318c4519eb510c5954317862e1fc2622c8b72ca2266e3e0856f2501168605380be88c718f4b24863d01da043c434899b0ade170c2f28c4518ca059440685031cb24ac4755846312aa168231ecc6f12de48749ca863d19ea58fc43488751aad33d60b7856f01da31bc4b9926b25c20cd419089710d1225bc90e85c3072a21a408782cd28860e0c4029387059a0dfc0dd8d031bb22c3c760851b0f0e0bba31ed3950ade03b463789710d12170c958863d021e21a46a594a5250118f663789710d1215bc2e180ed256205bc08a897324d604fc03892e1066a0c841ca810f059a0e0c9bb8395059a0dfc0dd831510d22bec67a8ec1056a076417782450c7a454a9cac8692cb533e659288b710d222dcb378cf91712510c5f84cf987d6043c0768bf317c6201c36f8eaa87d70fac5a0964507d622dc592939519f2217c5f84cf9865a15dc08e87c317e65144a27830312da49acb3e92ed02860d3c0fe887519f14e56434832d023a1f0c2308bf324e6201c4eb939512021e1c3c882ff05860bcc5f196818bae326e8bb8c9aacff190c3de408385fe0c0c165865b0105513e465944eacfb0cb43e1896d1202449c17f878705860bc2b3dc40d098d59e68dd8bf2ac8b0facb228b40acef175c2de564587d6591459256758f8258a2b39c5e9080a46aab22c3eb2c8a22dab38c67f0b8e0f6c94f5645ac8a2e22b37c8692c972e7408a932b17e55916b228115265621a45f9564588c2595c5ce563383ae009a1f5d633116e0facb258b110ade5914a8384d7167159164b9896d224e1e1c976866f065a1f0c2b79645167219fc597564bac9659a2b2fc5d70a59592e4348c6f12e625b489392ed0b8615bc997832d023a15bc4b9926b02861f0c2ef88752c96140c3c888bb083637121f5d633116e597c58883eb2cdb21d45a3566b8b8617d21f5c56f0b860fac3c3879122ee2cfa201c5032962145c4ae80e307ba) (q (ReplayFast.packedGroup 6 0x113423b48bf97fe0ccc08a96b688f334948a188bf103610ac199816f022a15dc2e8846108f21f044e896d92c264a1cb528787136224f4776884124fe582c07686d3177a1d240c48515016e11ca23ccd25228622fc40d842b066605bc1af81150aee174423090f1178e2fac26c85c707b6578c4bb878701da21040c486d32d9602dc23c8da3172252b44a082a92d7d368e2e88189016e2f1c5f5867909b2171c1ed96069a4b450c45f842b02de04542e8846121e2336c3e096d92c261e1c4d888bd127a44f4b0591db1dda1b4c43980ed17ca2f040c485c707b6108c9d84cdb90e62fe24aac2a1077122fe2159143117e25524add6bf289d25560b781150aee179423090f112aa53045ff9613136222f4b0591db17d22e3c5e28503289e106c45d495588c205bc87883330aee2554b6c8beb178e52b4aec48bf8856450c08a82cd117e1e1c4aa8bff256a584c45e8eed01da52a45b0495588c205bc87887912baa288cb5348bf822a5b645ff846102de43c419985770ba2172c5f58bc707b622fc94f851701da19fc4ad818916c6226ca00833f23b6108c2fe90e892970e44692442b929621744aa91430856252c2e888670b0205bc08a85e5257a336c5d84d31927e48149e44cdb8aee2ed45bf8bad0b961f0c19687911a624c624aad3a1228610ac4a5886708c2336c5d895d312aa1e1c5da8b7f0b961b64b574cdb8ba205bc41085e70a1616f41eb810d1c9a16043ee839d2da2215c6a683850d96117a4a5c42b228615dc66d894b06420cd41969201176e5bac40d87c10e6a05bc2e8846116a22dfc6d182cd12da547c1c38b692c4e1c243c388490fda2764337894928e6588c5d55201ad1210aa4a5ccdb085648045db87c1082604542bb85e5141e282c5d685031b4625b493596e311761fcc0a081431756100433d888f099e03144a54da393ae45b45b44d3189922eb49e98bb499b710ac8a1816f0aee1744230942106420cd419696892c0a206c4398dab1b4634c416683872c26589c4a88787296203b466d8188ac0b5a245d68bb7176a1e44b025689a702574c3c38bb7176a58162e596b2a84310ac90096d3284152a619f82f0a84316045d685c7176e508427b8bb0a8431f0408a85e52632501e3c88bb4a633140c2bb93190fe20feca105201aba61e1c2bb9689176d24deb098dae8857450c21592bd12aa24dc8a1842b08c205bc8789201174d4f4e2e386d90f224f4c3f8831701da26cc0c4893f016e501a900cbad10ba5ba249bd14308564af4b6a893712ab0cb45bf493788c2450c0b790f108564af45d68ba70aee2dfc3e195d9176910ae230914302de43c42e889552dd652a45d6842b016e062407696ef174d10aeb028ba70b8e15dc33c83db2dde04ec2159201126e1e1c49f913d29eb1b4c23954a9add6581408a857729ea03b45d689771b2253e4b0988bc92ef171c33c94a912ee1a2429e89b324fd53d6b02816f031202dc5d68ba707b6578c3c38bb7227a1f04369927f29ea11cab75c7e30e6a220ab74d62b17695b2e40d816f059a4a224aac461228605bc87896cb066a0cb44aa96eb01da2eb4b7496ef8b8e15dca5489512c262edab75c81b064211840b785d1031221cc66dccdb1a624d9616682ed070e070c2d04955974e450c0b7846121e22eb45db8bb507b6171c2bb87910a2e25544e49364ad975b4cb6556e990e63632b69c87317615b2e8a1846102de43c45da8bad174e15dcb6595d8a1e3043c87854d3867e463a878c5d1031215e4a7490f0a287450cb6994d32dd22174b7556ed81962d9ab75c333174a57045b356e990e62e7ab5ac7c12c35534eb5a96d292971c1ca69894b129223444ec9397831a167c9cb547389d610142c094732c395b9e322863b087d4c662bb87f1136626ec34488c30a2e4c640a156e38aee25b493587f302865b8633780712c395b4e8a1885d2da55b5642d8bb0a2875b548a196b5174558b6b168bf6a2875b5419992cb22865b8c43396e10f222e6ab70c3330b960454b7086d92b3a0ccc9658b66adcb5afc48f83b8ab3b0aa41dc92a7123a167cace56d9866615dcb44c7c12d11450eb7195bf07b20f4cae987a70f760ccc96585cb2db2219c5cf86d922862e6422684cf08de24f44a3962316cd450e502810d0af2142c19981150ba25b44a148b7d22864c2406088cb03255b66b7195bf07b2574c3c383332596172c4338b952db22e7ab71c33325962e9450196a6adc30ccc9658b9eadab5b545da56df8dba11d2b6ec0c10dfa450ab6dc79125355b6626c9539278f25044e493c6adaf36449c18da0adab2e4c0b2963d1386037498656d3822a2e4c9958bb6ada31f742e885e7263e10142758131136a453c22e85bd109e12fab67c0c1227d5b363528774ad971f045db56c9864e0474b5b56c78f860c9c3f846a98c761aa2b1ec5cb2c795afe199896d24d6240497691271dda476c17f83030eee038cb5f56c5909601548eb56c386565b060c581ac9a430abc1508d20ad7f0b2c8bf884aad5b043cb5656a18b525a82b5ec2ab07755aee17a86432b8d5ae63c88832ad6f172c1c886df076a478c930c91d0b3e4982b5ac3332c315ace36f8c5eab3f0e1cacf8384ad6316e40c456af8f8615dc893831728a726c42cf9452ad5b1eec49656ab917a49ac06e9297123e064c181828b07715aa644a88e4ac5f) (ReplayFast.packedGroup 6 0x1f8c92d87f10fe61e1c337913d07f25b2c4448b890ece0474a27843f07f622ea304c7c12712182489a91bb13ba112c22680c1171224945ec938314562fb45ad82b125d13afe0648465018a49145f185c702062fcc2ee8461177e0f6c98b8b9d02de206c0c494011d7e0c84193833117124d945ad4ebf820617740b781892bea206c9228be30ad2140c3e0866b24b61fcc33f8b5b06aa3cfc75f808b27493cfe3e08a310bca0d5475f8f3f223a4c645c4811d289e22ec4b691fca6330d5409382cd02ba0bb40239422a62f15a40b28813271246ec4ea8b890d120d0428b878705e20b0c1c58912a4b758bc5b94c5f8f82586c1da8535282a247a515c12701220d248a8488d85562d6a064c0c9262e2fc45f98be317da172c3c886d918bd11961958bae8193031409a85e524b64c5c5df858717e228ac5178bf317c6172c3e0880726a215a43c889d513ae27644ed8c5f0d1211944b6894923da145c28d816102c61fb41ec803908ce03cc33788b113a622345ec811b080203244d75317865603145d7857f2bc21e1c5f88bf30b960e4494e525b818a104c92d8bf10ae6172c5f9935113aa1a24b6d8be2a5e3172c1c894c2a59b172c919525b88c2175c2bf81052bee53a492d929f973a499e0b78188a4b7118492d816517e22fcc9328b88a4b715fc2eb95f7138e04148d9c127068205724e5c7870e0525863db87a50c49255e3c386d3227914e62b985c707b6145c3f48424899f4d8c3f640c586565b0c062895710ba10ac29c8b21018a2cb43e08873164e133caf288f981962c52304c5e502ca258229cc0c510ba031421589cb164e182458c881b02de17442308b2d0f8246cc591856911f22c7492d89b10a720c841938331162e2c4c166951f070e51ccb13866f0f0e1fb229cc40509d6160459185690fe21fcc3c3866f0a7244f292dc7c1243a5834b6e884891f319e426c8b15055223e28d9d3a101891826304914390ba2cb2304c1650bca1f04409938913aa275c49c92c7226a14d429f80c127422c8c304844b227e2c7433c90f189b24b324e5c8730189255e19590f12d85031621580c516551ace28b89570d121acc4d992f0928b19ec3f74703a2c61fc237fc38d246614be96483b48a1320846a683850a0f1b3c22f4317a2a616f2062c5cb21e210ac2e889e713c6141c59185690f220c5c5908509164e1b6426780c518be2c64596816f257a450c58b450990ce2cb41c895da862f10ac4e5850716461e442b485810b9643c42848867164e1b642978b19257a2c5c3e18327062e514c3f84539a8e6191421f452f8f22140c2e581652d1e5094464844b2d9e0642284c7910ad21f8c4418b2d0f824d444ea89d70d1225b428b87ed07b219bc4e94507a1e210ac9338b212bae46cc59386d9253e2cb44f189e70b96031458c92bd162e0c9c08e959d1629031626786d9089a172c2f28165101a48cca1289c3139a272429785370a72141c284894724b625144b687ed09561c0c37f846f08ea19d406280c912ca00d444a529f8b96575c62f526793960434285842b13d227942c085cb21e21f8c8d98b2711061b64b688b17064e0474ae98b150f0e56728d9c5cb10ce2cb4ae987872d65450e3e1832727a5373e3e183272bb1272e21591431396373c2e58b23163a0f6c3c8867909b250149e349cba28643c421586d90b96118458e84d91396533c8d949cb963a19e44e589a10ea20aa458a5143a28610ac593520187b256fa8d9c4791631450e2e5842b10ce450c6e78b23165a2c741ed879126a2254c28b51438b9643c42158461165a4d444ea92052ba611e43c39233163143c62158b1a9d7701c4943447982de43c2215c47910ba11e48d99143085605bc1af8ebb257a480419981150aee2d945bc87c32d7e172c36c88cb031e167c18b87870f22574c5b85201866604542e882a9254e0ee42c9859d1236247448f8947127e25b4935962323b63bb403880ed031202dc90086d917be2e3c3e196e2a40311dc23a83d909924a1c2218b850cde4bb275dc8670b020ccc08a857717ee172c95e8b8b0f862dd4b5591db1dda01c475d8be524c6145498b912709d626c45ed80dd29f93aee3e18333022a1744ae993090f0e232c48f912703260ee44d8828b1d7546ce8d9885d08f146ce23c842b228646cc95e846102de43c4199920116f211840b790f116d658ac5b85201866604542e882a90772247c4b6926b1dda03b40c480b724022e3c5e2867925d9480615492a70b261b64ace94af0f2213645de51b388f210ac199811510ce5adc5fb4cdb8af2499a45fcee31d6209d478544798856450c2308479117e46cc66d84612366206c08a85d124021e1c420929f172252b45bd833302de04540c596ab07563bb41c280ed1c7e062294fc33302de5b2c5bd8189055203b41dc92d91dd9480623091b324022dea943c581080a13ac22052018666045415483b91236247c4a3896d24d6588c3f791db2dc22f828d9c81b066605bc08a85d10f825b64b0996a50f0e26c445e88412c16476c77685fd0cde01c407684431b470fe40c44cdb99b622fe23c842b117e450a4a0c3d5236522fe199816f022a174445f87c113a25b64b5a96130f0e26c445e893d2c16476c776866f00e203b4b0e818922ee02dc4a04d25859a52a24bbcb590f222d824a0c39104ea2fa45ef85c70a2a))) (q (ReplayFast.packedGroup 6 0x454c93d570f8b2617cab86c5db07ca47740c08496aa17233406e894912de542aa30c45509d25182b85c10f24cd5ac62ed85170a360f6407696b1092d5c263468442983715bc3e0884929261c2460d56ff8cf65bfab83cc392926309a9f2d5b527c94f2e26893cb2a814e1633c9384ae075c0c4ea52778aa6049493b5705881615826a5c5c31a951c463889338a5df19ec9774da19b424cac6ae48f191e225eab81c90f06d9365e3229196916f22dc6cb570182de3932b7fc2ad2c955bf63c396c6a7e31f749f84369893a01360268368adf731bc06256f987165bde15783b6adeb26741db56f389ba17e2b71c5d92dc55bc648c88e6addf135c29c56eb87fa54fc4b7894727bd33ae0628ceaadd3505c49156e38dda44f2b70d3ad2dbb44a4420417781fa05dab68c56f2da15b6e08e8192ada7488c89056d19236248c90e92472be95b3e1aa824098a3031462856c983ea5562b61c1bd03760dfa961c7b9258524ee212893b24fd456e1c7883287131f741ce9413063e456c1c456b78bde0312b5ac6450c864922b59c0c122b95abe26983fd01965aba6bbc6150de535a66b484dd09a235da6b4cd6909aa35ba48ac165101a2452698c5c50ade062c23186d909b617cc6988970922b09241c786db06da245441a56af8e164edab55c38f10695a9e3d393aca457171491556318b8a58c298dd31b06d95a9602e8026a91b15a4a4653f38ae64fcab44c295049559c65f48bc507b62f4aafad4b5270d05de0bb95f4acdb2fc4a4d8b8e99830a841558cc0a7eb4fd424b562f85422de2b15c48928014a9e08e92a6ac4f259c4d34ee9808e029c77482528f371e6c47986849227059448956078b9258163c89232abf3578c2b793d312f624944b9896d12de4a5c06e87c3064e0474a0a9421223e0c0c3f983b903261e240b080590cae07dc145917f859645fc0e840f5858a038c47d889701ea03cc01c93608ce719cc99c55e58f4e1e12af1c56f27a625ec4928971240a25bc48685c502ca0e34406836d076e578612f8834abb70aac1578b5cabb3031458f55d5867e47c2ad2d2d90775117e88e845eab3b019c06b48cf919e063aa9acb1505522c9aa02c56f0f820454b098e4312de501489954eb8ade4f4aa74c3e52b35530e2a785bca98315cc33c83fd0a065342088c3e523ba4dec08854b78b9248caa58c333296d52be1c6880d2c4220caa54c2a9076d525e91193d2a8a705bc2de542587da17329e5d3cb12e5044608695a5022150563e1811d05fe240c92391ed28295086b6389b1137603749239415a23e50162c985f4a7a717142fa53c98b360ff42689534a78f247c4b687eea5ab08d435849bda5aa26f29d8c0ed25c14d962e588350b3611ba99fc80724214c66266933ea62f1d4ca0952a18e4a0d22064c2a916e1031606281a901914a7e9c48d58a4b70cc41938b4ca3fb0f6c8ac46b38b8e0f6c33c86b2a2b315a42e385168a1314242de5135ab3657dc2eb81052cd943ae04894969b9f1f044e885350e05272e3c389c782064a82463c11d13a11bfe0818dcf2b35100e2eb857f2bee271c0ae43498fba0e74a09432b8bae15fc08295f7138e3cfa064c0c50656118406485eb175e0d2420188150dfe2f8c2b488c717120c9c42d8bed13962d6c158867b22c64bba4e5c103064e1f0c5f185690bba28c4516809106aa45442a98121024a43ac5ce8959223a009c02382f5055e272a875c11d064e1f0c9ee961711960a7c4b694eb2bf1231e0648403018a0d241958baf0206216c4e28a2b17da2e745ad87f5856219ec19888c68dff100c92280c488070cac5d78bf10fea2f8c2b4879108062d6c19886ff17121f0c08e931313624a5c18181cb16e51bfe1958baf08062d6c1988bf10fea2f8c3c885cb018a03244e286ff1739100e5f887f517c61e442b485030b9603141a4858708260cac5d781350bca118404890eb17121f0c193811d0fe2498c4d889b307b24a5c4ae868906060bfc1fd8441088a1a9427e84a1080543ae0818a2a8feb2fc42e580c50692161c1958baf019217ac230850b2b36175c08295e1021a1e1c3fa8b5b1b9e2e2408e90eb173a05bc41093a5031143ae3e18331071a48cc4e189c9139e4a5c4b6892506061fbc0fb83b29b9f17ac09387dd068246ac21691508feb03141a4810517e20cac5d78a2b2d922e221a4c32b175e032406284610fc62efc3fa85dd102a0d245ad83310cfe49145f183db2ce21e1c42d884117da140435884d922260fc632283f092b31774933434981921fd45df832b175e0314230924517c60f6c1a48b89064e0d5442d8bed0a0219e426c90eb22b243a21a4c34902062dcc5df8be307b6171c5d7846110b62fb4280867909b20aa4359878705ea461c15e90ca8d6715cc35947f5977e0cac5d780c517e225645ad83310cfe1fd45f187912ce11fd65df857308c2175c2bf81052bc257dc3c394e9226a1fd24accbf1177e15cc1958baf019247f45f18959173a4af46e78b88a3fb2efc2b9832b175e031423085d70afe0414af095f70f0e53a44e38f3f17121f0c19387f1226b26cc90292cd253d3cfe093834902b93afea098609a3b20e12232d2c907650326062832b019217742328bf3020649145f185030b8e3afc2c38609173a05bc0c48f3f064e0cc45c48a2b16b53cfe5f185690a062fcc3e085dd0bca) (q (ReplayFast.packedGroup 6 0x2e7a1f6c34500ae2fe21ccd1b91081015e1a287e30bde34c41f681a7068a015c67a946480af0d1402b87e30bde34c202bc89f068a17bc1cc80570f7259b45ff40578732015cb344399913e0d141cc899718e50e663c3889f068a0e644cbc997224225bc90e963e80af0d143f185ef00ae34c64148880932f2e1ca4d8bea80af227c1f6834500ae043c8ee92af132e13745e24997821e47742b787e30bde17e44cb897312da449c69852af90361ee4957854713c934c6a568b810cf21fb24cbc10f0bb65c2c3c3852d092244f44404057913e04541f6834500ae137426a89970f0e31cca4d8b8717022e148909713228a25bc37e80c101ba48749cb4c7397d6519c5c849978bb605bc2f78399293659b45c08b85103644f48a283c30dce4cea1ccc56f17d60e648904057913e0d1402b856f0bf225cc4b6912712de4874b1f8b9080af227c1f683450f0e15bc2fc8975134225cc935896f0bb6118408a816f0bde1794a568399293659b45c3913d078e140c02b899712ba03b437e870707f625645c28c1b8916120c25f4399a95a25cc4b68b91065a4bbc97683c907322d8a44fc3ed068a1f8c2f7944311010fb61a281a70ade0fb4698950f0bf225bc06e9637113e528461685c32e0d227e2b783ed034e34c4a8785f912de48741a2889f18e6171460d489f87da227c0d3834507da34c42b7950f0bf225bc90e9434913f1ee444f4d31822a0fb41a2915b09b634c28adcb9726562f52698c3450ade34c42fc43ed868a069c1f685c52caa0fb41a2856f1a624f4a1f6c345034e456c1f69464ac6f526cb335465965a526c58b43eda2b60d141f65435a86a170460d5435987e4e246324c1b8ade17e44b7921d18362cb2639d63718e50fb60d38b2d16322caca2585c107da2c8a8adc34522b534a606e9613248234a29bbc5db2cc9485e23e85bca2b70454a18915b28ca1ee4a1a921726ed456e08a915b26ee0fb63dc83ecaccb16e40be849caaa32d8c9958b4ea8cb04542b794ad1c8650d44b785f522425bcc2c993772266493c5e3543581ba584cb3243ed8bb6043c29683ed24a615342a5833d05e206f417a943507860c72a1ac3d30bb65194a1a9302a8cb0f4cb70943583b245d2a18cba326562ffa3f3c5db037609448b9824f12fe187400b800f01761274a1a83d901da4d5220bc5db01da0604a32851880af1e4c28181150ade1794970813f26aa0cd43f3803112ba105c02b93afaaa20f7a9bbcbeb26562e6a8add1211a6325bc06e921d188b58fcb3249978bb61b4c3a587e925c203b428a818909160fe487444158b8a15bc28192b126c2257401c862d0caa105433ac68507be19c649589888a6f115c1294399869e50b21a2c345104217ac0d3856f073217149e9896f12e203749028997164e14dc58b8671163e1b6433a882f1263167c88f4675834e1e1c3c89669164519c63e1856f27a625cc4b68c450fda19e43388675163a24c49d78b22926311844f189e70ade4f4c4b892050d121714958936100720f7c49886db105e202c4048964988b1e1c3c889e51645265e1cc8345034e0eb42f7818b0a6e456c62281a7068a0e6429b915b0ade4f4c4b9896d12e2481434485c5072e477c0b78821070a217c1d685ef132e449ca188b83169a1b646988831016e4ddcb2bc5d72e154dde3f18b87256203b4b2b82e326ee09cc13c83c9205d595e1a782f52a62595a4cbc345073214dc8ad856f27a625bc94b839723be0b0c3c387912cd2265a8adc56f27a625cc4b688210bd6456c5c5932d224e2f943c389e4a2b715bc9e985eb10420e5c8ef82c322b625c490285c51c865c528adc56f27a625bc94b87870f22265c4f2c5db02de142cb85810f236a14b24cbc115170e1f0c19682fe8a6f4af41a24399868a0e5c8ef82c310be069c5958bf7022a4af45c787c3065a14dc5e983992df514de0d38b2b065a1f0c08a856f2dda0e664b7929705fd0d160d3856f068a2c64593885f165617149e9880d12de25c406e920527ba2c5c1cc8b1f2d1e1b64b8b8b22873315bc42f8b2b27a625bc06e93dd162e17144b89205067a25cc49c880d02ca2c9c8ad85db0b8a27944f4856f0bca1e1c3c88b23249e043c58e92530a5a0bc433c84dd0a920f641f682d1084a14fc29b83fd031a24d459080c1089650a42634345868a5c6c1cc885f17462f4c2e184db132d5c6e42f8bf687330e642b7885f2cb25bb689085f92de62fa426484d5178a2f7c22a970c8733217c5d14345834e0eb42f7818b068a0e64622c463179d0e661a281a7073215bcb2c93d2873315bc9e9897312da2e5c1cc8b7d265a449c9768c4517361e1c33c80ed22ee2e521cccb9707321e1c3c8889f17350e661cc87dd0db2136c2b793d312ea26844b892050b8a0eb42f78d31105e20c440288570dfa09cc3a643458ade4f4c4b780dd248215bc9e9897312da2e7cb8d80c12dda2e648a28b950cf24bb45be87dd0732390c1a2571b8ade4f4c4b7971981ba281608a8192868b15bc9e9897324d625b44b892050b8a4bac5a78345231e2814b8ac6db105d28161a28a0514121e1c3c8971517355c5e4178787113d598e07f9662913f0cf444f5715821e516aa16c66f28595c4e22a84e52815542646680dd129225bca8484aaae2317a4aa3927a86d316dc24d84f30b7616dc1b48188862f551418b527b8c4a) (ReplayFast.packedGroup 6 0x50543bb811d13460ee4afc87c30bca2a1c2fa91210bf2164c2c6911f119625b448088bb0fe60c0c20c862b0caa07dc3cd4a87864e0ee43e1811d12de25cc06e929712da4f7488f819306061fcc0b0805905160aac32b917e81eb30bc07a80572c9e2ec4b2a8a8719b344845d64a87976225bc06e93dd172615bc4b9896d02061f0c2ed816f24ce05dc05d80bd0aaa2a1c40d951d1c9a009c0928cd9174e161c4a0808722a20c843f987f10cde1e1c223848b22793366092881b0ade19e493e87ed06421e1c89e82f50dde46e40e3854519b12a1e081816f0bb6499c05e80bb02ee15bc4b9896d25de25c4902896f2caa1f0c08e85e5280e2e9c5d6850312ba0fec5da85c10b0e15bc3c893610db61fb41ec882f0cde11144028087012239345438026a80f25cc4b6856f0cf21fb4a038bacacab040ca4d856f248a4774b2a93d32de6363ab2ad28b0f0e040c8ee87c30bb625bc4b980dd12da4f743f686791ab236440b79267104217ac86b564f80ae17bcb604df9a24237e2b1bc1151dd955461a28c36a9430ccc6135475901a4d2e2e293d321a3453441a4c2f831617bc02b81ad01ea43449a59245185e2e2c5be8b8728cf0594a32d6f90b822672a1ac3df01e650c645a892ea7cb170428b53b18a22143c16c539788aa530c263534b80ae03d40c585ef035a43445bf8b8f2bc62df2989c80d0db65aaa868c1030bb61f8c0b7926702ee02ec05e85552626491440d951d1c9a009c5bf934b17162e445c382af224225ec49290d110824e5c8dc50d1a48a2e1c890897b124a2e2c157881b1c9a15543db93970b7a115c22a847d0fb62e1475f84d510aa2d9415e870b21a14e5e092854507720c84198815d010a2d329a5c5ef2657210c44453138fc617bc44540f58bb6015c2b785ef031603d43769313265604741939421282a268c1dc87870586216c420881b035a040c178835505565542995c0f500ae17bc0c581ad2656491442d933b97222df4ab48b86a657062c2f78057035a03d42ed86ed103621043c3885b248a2e4409a856f0f8227fc4fd8b870b8244844ca896f12e225cc06e921d0d1225b49c388490a2e1fb42cf880f1022194c01c862d031e226408c88b901e54c4e61780f500ae526c42d8bb6985f015c5bf43ebabf215bc9e989710d121714af18c2724ce5c2c07683eb185d3c3622a84e9093503d60c585ef00ae06b407a87c3171e1f0c98995e316fa19ac2b793d312de03743e185410206176c9338f0d170e0e443c891f30b3e063a989c7c316fd33061c58ba281eb03d40c585ef00ae06b4081856f26262e3c08e8327284250544d183b90f0e0b0c178835519814c4e02b8bb4a1af176c28591b52b3503d602b80f521ae578cafc8b7ca1af15bc9e98c6792de0374622cb7f27ba2e4a47cc3fb26964fba07ac56f27a625cc4b6818b0bde015c0d6810311f2176c1af816f24ce155463395f91e1a03d43f88791170d03d6afc856f27a625cc4b689710d1217142308331188a04645c392b126c21e4486b80f500721fb423e80f30c5a22d446c81af072247cc40285bd1d663b8c1718e48a2b702448a850d7866215bc9e9897312da25c434485c525624d843c880f500721fb4079862d117222d449988d907be06bc20e839121ae40ec1719108988b0cc439a84610bca2e1c2b793d312e625b44b8868912de1e446224f0d82de176c285959b251612043c385bd100a0e448f94c6780ae062c2f781ad0e6a11842f28b7f023a526c6338bad02de040c2aa85db24ce142cacd84810b7a20845db4d4980e2057247cc0570bde062c09a81ac88c71e44b5843458ade0d1445e926b01ba25cc2fa91210b26447c6a44345822a3bb4970832d1a69015e02b88750689105647c8b2087db491c2fc4345834e0d141f687c10ade4a0459543ed868a210c2f781a7075a062c02b873508c6045420a915b00ae17bc0d383ad03161cd42318345293610541f6944317050fb608a88430bde0eb40c5873508c6456c2f783ad03161cd42318f0d022a1f042f28bd307da2f2c1ca833d021e593a786d49b1705105602b8875068a105478652c18d4a10fa786c7c10ade17bc940966c882b0d143e0856f2502105244fc395059a47bc1bf95c30376227a20ac057068a10545208a451e1a227e1ca833d021e227c6394f0d948a290402b8345082a0e542b78be9067a448444f897316c231cc9358335276134c622a9474882b04543e088430ade4a04a1843ed8ade4f4c4b9896d12e21a244b787910fda1fc419a8414868b0fb40d3834516590c5e28585e908aa13a4aa3831698cf15bc9e9897312da25c4344896f0f22319a67ac5e9258131ce16685db24ce0bb417880bd1e19319e9898c45882a1fb2524c5e908aa13a4aa3913b0dd61b9493d4997859a0dfc0dd816f0706227c011915687db015c43a83450ade2ffc9e9897324d625bc06e8a47022a17944cb8b91295a0fb24cbc3450ade2ffc9e9896f243a037402b85ef034e0eb40c5873508c62f54622897324d617142ed8a4d149204543f1833d072a0b348f792c5113e2d8c19a88c12c62050c5e380ed00e213cc8ee926727ca111a44fc2cd062a05bc1c185db1d82076417782ed22a6190c0c0836887db0cb4a349379264e58c21a2c86900af069c02b8b2700ae0d1463385ef068a1f8c698805707da2fdc08a932b2886))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6233bc7c1026a11842b7896f12e225cc06e921d0d1225b49c3938910921fc43f6859f101e20441988653031e04646688677173626549f283cd007203cc4588a0312cd334609a8cd1132a4f9401c862d286933466b58a2b19a135e61a081032cc6176c0b7881b12b2271c166951d1c9a02ec05e87b72b3e0bb4013894d038e15146d54945866225126a4c31701ea05b4b278d790fc635245ff95e3174935261a081031a92271c166946e9ba351b41764d798ade1f049408d110fc625bc90e9387271220145d18d4982de176c08189c724ce0b3461880bb1d4d34468908be887df032c5bc431781ea593c0b68317248a0fba30fd0d712b10fbe945878729d215bc30f8d1107de4f4cb798de887df53a494587872b360f6430f89731a9237a4af183ef1b09352626e953887df0d04b31959b07de0f4c082857f0bb65c2c16680bb2aae45d40db91f09a2353a49458787178e187e2b787c12502187c5e296f317ed187e2b787c1250225bc4b9921d12da21243f6861f0cf22fda30fcdbf0e12344218bd64f248a593c07a856f27360c5c9e98bfe862f05b4b27810529d24a2cacd83d301ea4e6c5e386490bb60c5c30f8d491af21154274954709361b941a087a7186618926a4d59b07b2041479f461f862e25cc49c816d2c9e53a4945959b07a603d49cd8bc707de15bc0be80bb091235246bc85e921ae598c3d388270c3e59149ce4d799af2578c6e84f3f92e624e42bf856f09a20ff48bd84270cfe01c479f8b62862f05bc4b989392c9e0414a74959b07a603d49cd8bc70bb615bc6a48be1062e06f40db941586820bb26a4d59b07b204142bf812709a20ff421383411a914e6eacd83d907a64a2c3248787020a15fc093856f0f824a04a0a94330bea17e42c98591099213444228a4117be276c22a954723da06440608d310f4e4e6aa19c56f0f824a044b7897301ba4874b06896d12724e1c42480c10fe2167c37e8321031e34c40ae853f00e2109c2688bdea82b15bc3e09281281353a45e2529f8ade4f4c8908dd998c650146ec4d8f9b1e2e9a925cecf04c23a0290bc5450a2247c66d580269b5f127424c845509fd337e888908d04be430a565c4d117552aae56593891555333e667938919bd36ae0428f3e9b1f13745d84d618b8a4782617c67b16a12b1e37684f309292aee6d293891abd1f9e94f8d908cab4ddc0c4460982de1822214c725111505b602b856f2c9e2aec0b680f52c9e0d0408185db00ae15bc4b7897301ba48744b68939158e30bc0b293890fce358433c84dd142228345da8655176e20542e081890b722da40c8818f2a760304065854108522eac3f680710f0e4fbcb708729098d35863f3896f243a30bc9c48ac712e21a24b27810300ae15bc6b08d8f2daa2ed26c7c5db1b5e36ac6d286ed23e11f9e4b7921d185e4e241af8ac702da593c2ed805702fa15546c7873509ba2ed432a8bb7102a2da415e87e704920a8c8388e6f242d363e4b7921d2712363a6b0c5130ca930beb27816d12e630bc4b680f500ae35845c992bd176d358633c856f0f821fb43c389c7172530be56389710d12593c08185db00ae15bc61792671aca358492286ed1abe47c60c493770b760f64420878727c930be563896f01ea593c02b817d017602f46178d8f976a5b545db4c2f8aaa176c5da8c2f17252b1eb2780571b1e2b1a8bdc93912da15fca0449c182ba0fbc4e094589b1f20341c791f31b131e1c3c8928b17592b1e07a964f00ae2b1a619c1bd18652b1e1a08127158e47c45c94ac790521f8c2f7888482db593c02b856f02da2aee9e991210cab2ed49228bac82db03d4b278341024e040cb3185db00ae25bc90e865527122aec563818902da363c6c48057174d363e1a081270fba43d42f581032cc62e9c2c389412d320622563c10322f62b2c566801728752aee1a081270206598c05d80bd22f61f7487a8ba70b0e4544a96917e8cab19544b9896d12e248144b7921d2c9e03d402b856f158e363c2e28aba958f040c2ed926717252aee1a081270206598c05d80bd2c7e4af44e3917b0f0e50ca32ac96f243a03d4b278341024e040cb3185db00ae19549c48abb158e2ed40c4816d2daa45eea0a8d911b1302348a84ac78682049c0819663017602f456396d528292aee4b7921d2712176c6c48abb175a20342e28971240a25bc281879126c2355c41783d924952aee09385db0a1615fcacd91dd2b1e05741f78abb1b2217ac3ee89c122f136264068127017602f4a0a838f0fba47cc87a87870f224a2c56094071b1119564b780f52c9e0d0409381032cc6176c02b86551b1e499c6b08d591aca45ec8a8808d2c7d363e1a081270206598c2ed817d017602f42aa8ac72c7e4af4a0a8c2f8682040cb3189c7059a206ca8e87b705da39341c38027038e2534b0681d7010a153c06095ec958f363c5648ac7280d19564b881030bb61f8c2f78829185e59549338d5f1ac235642798654acab0d0409381032cc602ec05e899b282a47c4b1fcaad1556501c6ac5421810e4542a0acd9115962b34a03d15122ff021c0134c2f820647746ac92bd11091e6e2e289710d1215bc958879a950f1714989490188aa130a3cdc96f243a31246af92bd2c7e369232ac5c10d1215bc231458da482313a07acc2f01ea106620c83270ade04744d182af077110662b79421064e) (q (ReplayFast.packedGroup 6 0x22249c186e88f371794226895f02ca2e4a374d6d72896357227cc0b7248a1fb42e184cf068215bc2fa896f243a2aec4b9893912e224fc3f185ef0fce500426b868b07b6452c3c3847105ea167402388890dd213e437f88f92d291bfe02393cc8dd31f8c2f7888907b6170c2b7868b09ae17d44b7921d0e222aac4b9893912e21a2406e90e92dde1fa429f9113031a36843ac80c129d91a6692287ed0b86133c1a081270ade17d44b7921d0e222aac4b8893f0206177434c86e922a2021c04691788dd32aec2e1856f0fc61e6c3f34699a48a1fb42e184cf0682049cb31856f0bea25bc90e8711155625d44d08971127e040c2aa85dd0bde1bfc9b4858714564544667803d010e009c054911d014e1a6445b84db2dfd1a66287854f243a1c445558699087e24dc37492d2926f143c2a78551038e0bb490e871115561d743b987670da21894336830f20511a6634c868d0c4a1b8c3ac86d0899f15bc2fa896f01ba133ca4d944b1a451bfe55d856f0fc61f9ca0086fe8fdb356c6cd95691b251e6e34586ff0f0e0fc44204711955a4e2456646ff8b8617bc26b868b07b61e1c42088890da61da43b38473219609cc87e46778d321bfa2c6c269212d133e6b393dd1a6d0fae02b80c301ea593c1f585ef10b622dc4e2810312b202dc2b78ba90b86136c2fa896f12e2037449f8b7f0dba11d42ce911e87d7030cb27810312b2206c0b780f500ae062c1f583ef859a0d04acf964d05d90fae061964f02062564922817702de206c72680570aaa54742ee80f50ade062cb008d2b1a5a44844b889730d1225b4acf83ab1c7e029c1c1884105be1e1cb2491fd0fda133c33783dd011a45fa1eec58729be05721a2c76722790cae26b83db08e23bd495d40c387ba030c1f5832b01da03d42b78103021e0d144b9897b24d62494b1b8c43140630921eec05707d6030c6b2856f01ea0fbc4b780dd0656040c2c643458bea44842e18dc88187015c07a832b07d60d14076856f0206043c20c9551257a376494f85c112de25c44b980dd243a1a249358dd30a3258dc31a878b079a299462e95dd07ba1f04b068849270e167c408818f0236046461280c30e210d162b783ef12de03b4081810f189e0d1495e893687d70cac1f586772bc603b4081810f187d19de1f5832b0b8a15bc07693d312e21a24958896f01ba015c087879b2482357a1f5c32b0306060433b80ed0ade4f4c4b9926b2c6e25bc90e93510b8a25c434492b10206043c1f592bd18c919de2e2856f065603b49e989710d124ac402b86770f37040c0878c488cef0d7c2b780ed27a625cc9358057026a32dc2e2856f01da25c434492b1021e1e6c6974403904205bc2f583852d0e47642a89412865703d402b85ef031606b4201867716f215bc5e985c30bea25ec4928d8916c225c43448419171e28ac5e2832b17d247f43c389c714062e8a33bc4030ade4f4cafc95e312de48749a886771889362619892d08cef15bc9e9897b124a19da622cb6516f64af45b34403976a15bc1f7896f01ba25c46c88d89175231142018bad2d1e2e4a6c4c56f07de25bc4b88d91240a037495e8b7f1752447c2cf8d890b8a590a6c8d21d26a22eda37fc68d0c49100e1a081270dfe100a6b5c327077134b6697949b1b4934ae6cd949b1a59133e695949b1b210fbe9e985f50b86366218bc4d517ad05b6b7087a51ad503d618b83ef01ea598c07987dd00ae15bc2f7818b035a049c0818341248a43d40b691210bf2133c2da8be52de613545de8bd70b0e4c7a267d1210bb6062405d80bd17ca5bcc5de8a29280d05b6267816d12f624941f78de914070e2c5014de9adf22dd26bcc97b124a5be45f24d6b8c4a1edcb7044cf862e03cc40a83ef01ea4af4b3187dd0bd605b42ed80570ade17bc0c581ad02060d049228b9b0b8244844b7897312f603744b689251ad6057c0c8818f018215045cf8b670552032c5cc9145172a19e426793849ad7049c87a85db031202ec05e82bd14122d9c013895506622d3c90b808503ae46e418d823b05c62102668c50d28e10c5e1f780f302da03d4b278cd1062e578c688897b124a58b41c583b69a9304541999616987f15bc2e293d312e225cc344926b256258dc61f43ef81e6216c079816d01ea33440b295e32c9e0c5c5f4912112de03740c880c111620fbc5ef4cd181e603d495e816d0ade2e8c9e9897b124a19dc5b34a0385420eda33bc2a10ced27062e2883491631c94698467787220eda18bc1270fba0d0487a81032cc617ac2ed850b0afe566cac789c081e719dc6a483172c9e05b407a8057031619ac6bc80f317d62fe4a338ba481e7062c02b80f52c9e35240b6866b1af20d040818677062e04d42ed856f0dda2fac5d2912102ca25bc4b880dd121a1a24901819102360464079878710820bc440282c307160daa079c5c1148e292c28d93e507b200e489d80f326622f8233bc0570cee22c21f6c3ed13b522c63f185ef111119de0b68d49062e593c07a80570ced203e0a782428cef1bb43e085db0ade062c3358103068235e433b878710820bd440285b70b7621140c489db017a491c2fc84c9092a45d43268a2b07ed19de08196630dda1f042ed856f0cee17d489085f90b26164426488452922275c4ed896d23da1fc40c883310182203c2688bd7144a1154b4a849b081a4dfa407cbbd1456) (ReplayFast.packedGroup 6 0x268c90e9247296a14ea61cc2771ed130be4b785f6985b49b409f418d928e0374065818d0b3a552a613c823104a20dc8a987d310052aee1eb83d309392ab64038834955737ac3828d5494cb13445f391dd1785291e3c391e0932f0e44b7b49658bd62084668849b092e191493d495f8e12032c26a895f13b2276c4a491ed27b5257e42388490b3e150429e93b692af201caa788b713b614d449bd24727a522de45b954e91f317bc1d681ac916f276c065936a8fdb201c42343eb917a49ac06e89730fd90e5e9f184aa85bb1154b3d423b87d6062c2f781ad10ca021c594818b0bde06b41cb91df257a05bc432885f0bb6021c08a8571079222dc0c4970b01da0b8416e87e712e649ac970857101da1f9c4b9926b027e01c40b78821070a17ac2ed96870aa2504c24f823b171a0ca45af48b7872e176c201489f8e12390c42389db0feb491c8f687eda9c6164c98647058ae204543e5932f1c86164c89943eb87d64abc04385ef031606b4a21887117fa2ca408a85710e0a4cbc5c647058b2616442e08d470dd31f2c89946738afa494a20bc5712c610fae20b818b0bde06b40b7808707d60e541668383100a19cc58a8b27165a2ca4917852913b651ac59146738bde062c0d6839502de0b341c18805010e15c437485290fce25bc4b88973243a1a2493586730e0a2932339c18b0bde06b41ca958d23de0cf416692c502de0e0c2d987d50ac204c42948571022a209418a867318e6078c07681810cc24b8409f880307921e1c1758dd32a4a08445ac4705947248bc4fc46e997ea2ddc5fd8bfd27a6487c9174673859a0c540ec96c31d8248e417743eb810e0fac2948673165a2cac5919221162d19ce04383eb0a52105c08a85710fce25bc4b8897312ea037490e84f9240a49ac4d086730fda2ffc5c88beb148e292c5bd8bf90b8a447c721819302c6058406080c7228a2f1c26e86e900ef01dc078813e8dd3225415186db1cb620bc38287010dd11fb69468b8b171e457c5b247e7a7a634423cdce9d0b791c4607680b724cd1ba63c6879512c9105e374818b0bde06b41ca816f010e0cf41668383100a16dc43d889f132e2ddc5948bfb17fa2f9c63985710b8a44844b78971243a1a24aa7841709d22f72374c18b0bde06b4043887b07d519ce5ef854797c214e65c2922117ad13e690e80dd09f2047494694fd16f513e65c78b9116ca201caa744cf904a1c7c1ee4451803a008c1ea80d709810fae5948bfb17fa0fac5c643ef8ae24f4a1f5c5c50ae24cba1eec5e908aa13a4a61934286df02441ee432b816e53d208dc5450a8e5a1a07ac10b0311023649296f8810f030c1f7881506560fac02b85550bba03d42f7818b035a040c08d858706de598c0938341145654b4619915110b6021c0469179004e447416084512bb60e2c74a4451abb62d3c1988e9086df046c922810306de10645c3912110b625bc5c580dd2406044c22787f51699113e1aa915a86df10645be411b902a17742b784f90b8617d44b7897112e625ec06e890d127e1a2449c89250a720594901853f0236046433986e909ae170c2b783db0d160fc43c5859b07a2113c228836f099d1ba6922885b1af119ce42d96f9178114e62b784f90b8617d44b9893912e21a2449f9245102a17745cd8b9510b6135c1ed8b9f07e219e42ce964689f349145cb81651796170442d899d2df22f3a1f7c32b07d6030c2ee80f50ade0fbcb278103248a14e451584f90b8617d44bd89250ce62e945b186b386621a62339c56f0bea25ec492944b0d662d3a29cd2450ade13e42e185f512de25c44b9897b01ba1a2449c89250ce62fac5d292030a7e2f1c26b85390d330e2c1da46738ade170c2fa89710d1224fc4b7944b173619cc26b8b948ce748749c388050b365a2c1f844f997aa2f2c2e0944b172d133e2e0856f27ca146421384250f2600b433943f1a2b24d8c23743ef86560fac06180f507de491420c933a87df15bc20c83f10b8617d44b7921d1a52309c9c48c3886570fac02b80c30aaa177407a856f103611d4b27810312b202dc9b483ef257a216c26785c30bea25bc4bd89750832251c49289a10656161c5c584db16ca0aa4b118d89170a2d342028091088a19bcb25432b8ade170c2fa8971127e05bc2f78501170e0cac5c043ef8206256440d816f03160fbc2ee84751036040c4ac9369016e1f8c2f784cf083213e4444856f0b8617d44bd89250d322d34359c2ab25d11a661aa80910d4a0f7227cc56f0b8617d44b8893f2cba2e1c5c083db0d16255c23944cf88322e0a23ac16f0bba043c3dc941122790cae2e1832a87e33504a028c2c87d7015c06185550bba03d42b785ef07d6133c40a964f020649145d485c30bea25c44ba893f134213e4b3187dd024e0d0487a885b116e136c1f8858714564544a968087011a009c8bc914f014602a488e854f05821b7423a84fd098e1bf4617874a87e317bc28088b709b6170c40a85dd0d32210417a86d307e2324c5d68ba707b64e1487e825b212d1a663c38bad0d662e9a27cc05707d615bc07a8ba90b86319c2fa4475816e170c26d86dd08ea112c2de8ecf1df63a8412d82571d01133e1f58057018603d42b787e30bde593c08192450fda170c2fa896f243a2aac3888abb0a06133cb31812706821a6440285b72d4213e42099151007a021c01380a30f36))) (q (ReplayFast.packedGroup 6 0x3c0495331aa2e548c13f82691ec51e063bd878105e54c263bb82c891d7033445788eaa5e718bc0d7460585f21812974c1ed035d4b8609784ad0b760672969c32525554aee19294aaa56318fc35752af92de4874a9e529f80ba5392942c169033931962c98c64a4e348b49ec8500a4bf008c00a80be8027008400980bea47719249e8522d8b0a160c280521f88b6131a8f8cb7505622da28d7c019003e036247ac56f294518164c288f52ae6181416451ad80a63da6015807c98733da461c4509904217ac284517f82ea208492a938d070945ee1ca8d2ca2b71b3412a51598bda05a4668514ba296487c9c4514b8ade17e20e0c947243a0702899c807108e44c4986511d8f225b62889c57706661fc2876c6c50d820e12874c4bf0986103406b50d78df6432e00b81e2a06b016414581d09fbb409481a81f720193da67b48fdd04da09bc7d34fdd9ed23e5413c90ec9ed309ec13e82711f1530e67b48c391eca09fc8764c3984ea30e27b4d02f1ee209cc81f44118cd2104279fc7cb06053bd63668250895b1f7442b41c1895a070429e93a89d8325bc90e938912f6249494b897306661f0408b830310920ee414696be8963064c0c8853f0a8216742cf84af250a12c26f5c3091bd53a9e21083de9bd708540ef4de99036515a6e8cdd105e1376694992729ba705bc05d949c9b9305940c84da5824e1f541a690f49b431ec44014d9b829605240a393709b33059440992f30bf132de90e80dd196d364e0c981910a6a5c3a6c8c8cd2a16252429884ac936f17142fb401b8036008406b47af8f5e15f44db4d79a4be490223ad2af08e9359e2b28dd29abb15949f2463d8ade18f26adc5672ba1351e1878371235a46bc12a4d439866516a69bc32d261134b60db8ec09a57045c9a04d298b8a572a5ebc22f247529962f1941e92bf172ca67410187ca04348ee857b26f603b40808941299a04fa30fc4570da10e260b2921d01ba204cab5423b9cb2209c3c182f0831b0e244af885912be4af411d8389031a05bc4af85db0bd6021c30f8be70b822e3408e8d2a831b08ec1c4895f010e2f740c692bd171906362f5861f17ce44844b7885b17ea04740c68b7692bf0e24043823b034e29944af85e92a3a34b24afc389010e08ec0d38a6509f221b469b895f17c22f5c5b78c45a2421c24622495f84760e2404381a714ca21b427c8d291a6e062c06d872f12be44844b782bd1a822dec15780cb0e163f726a0c7071885257e5f5895f16e134de5fc8bdb17ca2dd4697d1210e2a3112696c6e90b1205bc40d8e4d0bb6040c1ac92670f5a2104178880305ea1b9c16a88372b691ba60b7881b1c9a176c2a885570fa61f3c2de951d2252115c3744d2989f221b45db8bb1175a2eac3838d23988a4482532c16f0bb617bc51f8a6517ba1ea44444a6597fa29944b78c430e2a2dda532d12117ce0414a748a652a7e2f0a30fc81b02de041430f47a988aa206c72687a899b3199c8ea47a98dda13a42678a4910821924b8846e98f5221022f8c11d0dd1151e056959c89f304149384389847605bc2ed84f90a8e17c41c48d23104233d42858be90b824fc466c811d171d0e265fb816f10422f7c26a8d2d1a522e3c09382cd071134b6890953f28122fa2694c11d12de06345bc45f189f24af469484f90476151c2f88d2d1a4617140b785db19b214d469793d29a5b176c0b784f9104208ec2a38d290be217145c5811d19b2040c93388550c1117c62e285f10b8a34b22f8cd2f0bee44842f884d517ae53a45dd4d2f92f624944cb4d2d97b62e2c5ba811d0196064c06e896f224255045f294e9178134a627c92bd0476069c2a38bb10b8a13e42ed816f16fe04746948bab1a573364691c8551042176c6914cd9904217ac66c4d298b8a13542fb896f031a2da266cccf50a9e4e5c9a180c109923362691c6091a23040c9334cd9a45a17da2a3c4f910c213e411d8087257a176c0b7882119262e345ee811d0a8e2f9c890896f01ba064c667c0cb16ed324e39283dc8a8f20842f5816f0bb6041486b926689f308ec0d384f90a8d2a9e9d18c2e8a8f17bc44344f98476069c2f7888509f2324c2948d11047614a41a687d50b1225c43448be90aca17042a38aa6992714a46498bfe996f06440c9859f0a75324e649896f1a21324e9d18b8e89f308ec0d385ef110a13e40818aa78b12049c1a6815d0faa176c4e39267059a1ec405e82ed0636085c0e3454781da06049ae85190f0e0f6440185398eda1d8424c44f98476069c2f7888509f220142db88250a52151c29c8aa7023a2fac890896f01ba064c06085db02ee040c1ac8c3324ce02ec05e8be12d2a0f54b224aa782de176c5548aa71a8613a4aa3971102060d6491c86eb05ea193489d45398b8a14e4910932f26da15b40608bd727062ef229ccb870aca4484940896f0a82037490e8193108e030437e8d310a71151e11d81a70bde22142948c93199e2e44081811d0bb605dc1ac8c3324ce02ec05e8beb0aca268c5268391004e0ed49f4832316c513e611d81a70bde22140c58529075632dc2a38ccf17d613e48904ccf92ae2dc49108b64996f05bc2ed845509d20f743a986090935324e66c84f989f225ba639c407087d26be4b79509128e26ba633d1e3076a31962cf9487123931164b78c4381ba487442388490b3e559a61fc91b1246) (q (ReplayFast.packedGroup 6 0x3245f185c3283503ce0798beb16e22fa40648be31446289c36a87891646266c0c78be7170e0d340648be317d203cc5f58b7124161e1c5138a230f122c8c4d28be50b8a1f542c488030d461a845ac8bbd054a15b43ccd6e9076d1e3e29994168f13201c2e2857127e217d4940896f12e21f243e2921d240a211c41a88330e1e18c4380d6270f311b561c88be8831f2fa40798beb100e03245f187cb24e6483c193928113ba0c841918be70ada24945ac8bbd274e0eda079cb7101e62f940648be317d21b545c387011646067c59f95f9031e2f9a380c571064a1f9c91192368dab2fa436a838d0e011b5607980c9075a222c0798be50daa2fa2380d2bd17351b560648be32952248c92393d30ae24c7459140f390c203ca35ec327076903ce0798b3f17ce03245f18be9033e53ac591897b0666249435e92ab17351af65f38be901e62cfc0cf8b23073e1af40648be329d625bc94b83330f86045c65640f381922f8c51480c903160eb40c781ac819303245f481a3167e17bc0798bcb018a50f2064d41f0daa2fac064838d03462cfc0b2969f022a2f9c4678861187d1b5606481a3167e1c045f3880d03522c8c92088d113ba1b545b847018192068c59f969f283d03260d18b3f0bca288ca198be901922fac3808be70f824d440d489d713b62c8c93591ed0aee04548ed93271dd91c06a198be901922fac4038b710daa27744928879132e2f9236ad22f10f22f92039c073267103265cd886717ca50cc5f4886317ce068c59f8a23144e06a40648b2301061af695e8b86810704542bb83330bca1f0c6b592a70e06246c48f89230b3216742cf81612d7e1e3c3c480dd252e2244041819306061c0436a82910d7950cea19885d17d550cea19943d90de2f9aa19c87317ca50cc5b854359886246aa19d5c10666507e0d48b22a83703cc5e5540f900e4ea29f1d36f0c494f2e2738900863f575418f52198faa48629d3c5890b8a1a9c04882af17ca21845f592732412276c3c39247237e503c2fb52d38b8a15c4b7492d2a63b069c0c78baca58f2034a0d8832938b0d6c8df418f83522f8c4308859033e2f945f48b3f0b8a063c5c389c5173605941c6899d01920eda0c7c19f167e21645f4886117ca06a45f1818f173644a69ee880d071a0374926418f86b216240cf8b3f10b22fa44308be503522f8c3e880c9031e06345e5418f823a171426d86d9136e25bc4b8897501ba48144d0818f0ea2167c337931c987f03245f24a2981862f9a4d2cbe317d217144d2819f167e20644cb49a597d2201c5f18b230ae21f9c4b7921d134928965f1869117ce03cc5e5886d17ca136c9f185f68d2315bcb30431797c60c5c591819f167e1a445f2886d010e2f9a40cc91b187e267490e8533274d1a460798bcb0b86136c2fb896f18861c245b84317862e2f8c0798bcb0b8615c42fa896f243a1a445f2944d17c62cfc72189a48d232f8c18b944d167e5014348431797c603cc5e585c3170e1f2c18b8be510322c8c2b88117064a17d44b7897b252e4874492830310920ee41468b7090332e1c0cf8b3f08321a464368be6862f2e1c5f180f31796136c2e183170ae22c8c0cf85f728ee2cfa18bc0f31796136c3e585c30be625bc90e916d16e103ce3488be7283e2eb440c8b23066603cc5f282af062e2fac1dc92c7123d20660d4941f062e03cc4448691a83e2eb43488b2310322e1c192831717d603cc5f282af0772246c90e95cf16e12066348886f164603cc5f2831717d62f8c40c8b3f1c861fd44ed89a5a45e2dc240cd41f062e2fac0798be5103251345cd4819975a5be49e5891a8d231eb41ac8589062e2fac0798be5283e2eb42ee8691227a21045cd88050b76206440b89a510061efc422808d13b926965148a25106e040c0c495b505e91a460d48be301e62f94a0f8bad055e0c5c5f58a29144a1b4c41d869122521f3c3c282c3033e2cfc0c68b9b10260e2c489469197c616243e988030cde1a445de856d09ba1d444d292472de5507e0d38b23062e2fac4388be703422cfca02940983562f8aa03c117065a0502a00c1a1167d4ea6192920e81e70c5c5f5887510da21cc5f38be30ade03cc59f819f16464ea44eb89732be94fc63e0833324214f964bd892501920ee29f1c96f27974874a9e8b709b3336641c4896e862f217c9e58316a7b7067c59f53cb96e22eb415085eb0bba216c15e93cb02de4f6c42a8de8a7b7215474c53cb96e20a845cd951504920e2c835431790be205442e885917c62f9c18b93bd010e2cfa18bcbad10ba21645f38b7110b62f945f18b870f860c9c2b7923724fa248c5de92472e260c5c2fc52c7a7521f8c42192c7276f068c44452c7a7522f945d6896d0f82582c33d8b59066615dc3f887872b8249ac59f81152c6e4b1c07696bf173634945c353a992da2eb4199857710b62fac3e087f10f0e21cc5d685dd066615dc09a8be3035a4e745cd944d227a2e1c3768ec12cd62f2a9cec38b25514e6e6219304a247154c2a29122a72b1bac31253858ada0ff49e5431f895a1f74aad831ea7070f34a1e537fa72a14b492884910af64f429bdc66123254da631a9368a6e32c8c5ac807917794dae31f83f6a6d314548d889ab0f3946a628a91b113561e620f2d1a903ca01ac2b052b188724ac2733ce67035d4d8e2518b6ea683128c5e4533b802e) (ReplayFast.packedGroup 6 0x57e45518ad90b0a55d2afcc3d32a924484afc85f8ac170f4caa481a32b722884b0584d10bf1582e0d18a948d3328841e99549292e204c34c96012c162b5c890896f243a553c547560b87a6552451081a32b72204c26885f912de4874aa789f8a5cf0ff426892e70286109c316832f26e958060d18a308d3324941e99549034656e42c295752c022a8c1928698ac030f4caa48a2110da58044ed9247224217e426a8af2ac034bd4afd8b8aa92f2a2c5264afd94422a2c92080dd11a225bc4ee8529292e2bf4afd8b0322422beaafdc8130e0e211a57ed24101ba25bc29494972b722bf489085f915ee57e65678af295fb2c044368afcabdb2c0c57d945f1551525e4378a449517525c406838d151604549208165283e2324915890f240a0db4431852915e21724af04a8b9516525caf6886314f157b62b893d312f624945018a6cabc70594a2f549790b22912545d5ed1516522cae58aa4951757b40d195e30ad6572c5518a8b292e280aafac3d307ae176c24a55cb8742008c00e812f2b9557b60d195ed25a628c2af6c3250346578ca458b010716489aaf1d5e310b221844318af715e62bc4adc838d27a625ec49294a91525578e2be95c2abbb2084668c5e70ba205bc668558d8faa5632aedc38d071250cc0b289c322661cec55655d586661f04a4655d187164fc2ae5c0d92509524627a9490ab9352343c889b3240a52da335c66b27d904263d98108ab1f17b40ba8cd0a6bb179ca8e457f8ade4d72084c57f021156362f385832bf555d63ea85ed025e57eaab9c5b30b5a1582973c56d25cd559e0cc968caabf012c0e3555b81465a5ca72526d822e0cb4a7c926d2a194d3e9e98533269d555e0d88659113155462ec8cf4aa970c9491b553b855253d2a35d46b13b5256e3e1811d2376256aa9cc32d022e1f0ca9196112dc954ce0f690ae88fb16f423e93a4902f1e9440b552386665702a8bc0ed2c6d4cde08b87c325da4cdc9bc4109821214aaa85c5352405514608e94511e7d4b3e9d18325259d4c161c49304aa130e349545507900e0e34a7ad2a3108d46562ad87cf273d10468ca8410a9bf126c05190e8a92b1764a4a5275a4ea0bba753c0311d4d04ce00e8025026657ea101d05d0406414a980c0792601533e82a8fd5052241aaa66c4ed281544de0389136a51305bc9449266a98703b495d4681a4da4aea0cdc62d083a1cf41ef86710d0102ae0cd80ab22cf43a406d48eb8912459a125c0a1052a128c475824aa97b195c0fd8059052249daa55c561061a5a6a8b8c65722e1528e3298685130e2614149884aa2e31a14aaf9170a36b01248da93a4a9371dcc44551b1807246c2302c0e30c09269e4c289a6a90f015432b81fd03a550c61f180390a2a50c20a6c05f029a024aa21c4352886025293cc21f24f1228e49988a300fd0fd602483f522ee465a791c0411e4551de34394d500fd51c62348bb8a8df19c42ff546d8c361be2a18d43101f5519e28a87e6935b145401c80e31359030e41480c2a8b745d429554598ad21e4495589b92d8d34de08b8d36a8af0e2cb1d5443abee0fcaa1fc9d51192204caba543d86665842a1ac1290ac150ce1c4838d2609507e0b2838d119d4d6638a9358a837204c42354178b821a42a04c38d292e0eda9d6c32725554c8e2b487910f824c8a782ce911d1e0be472f47458e761d147824817902e4eb2a01d43f2a194d763c8935c8ce71ecc33954018baa16f29f2c58906b20572956d2ad098d022e045815ca7b71e1c6ae49d1822a0ccc4e853cf821e24b29d3c165245503ce2e184cd01e54c9e2c28446a63b06f40dc83149d4f18b4753529d82ea20841cf8384a4ef0744aaf8682a4371f0442452198e1250d491b520f810e03128edc5d307ca12528e6c38d2951462e2e4879125394436403839125464e1a09ec13d0be9409e8b986c5239e095280bc8510b793bb60b295c89aef0aa45bb4c3fabb62d441568bb097d72cdc0628ba897d3186c16c4be78842229a5f2c5eb279d2f8e13590129797182c6bb4bbd98624dca5d6c12702460e8a5cdc12124ed2e1e3b982bc96e305bc1bc968696b30e6c90d46ad8d5a1aac3ea91cc967f2cfc89291030e6e441259fd107221a1d0c8874b23964652fca5e906a9647409c81f825f202d1c7e38f940a8f43189435591530f420b54a014a298332036a513c2232b29289619c918b26110f86016862b084214541f086710d0d288e0ac814b0ac1244e146871a906715c494047e781922eb4a00831717ce03245d6808728110c5e3c480c9175a21945f58317072a4864438812717d22c8c3f3896f243a244a18bcb87062e20cc59149a589b617da419c83317c603245d6886517d606843828b3e926f24dc4e6491390f62f948af8b708fcf20cc3f38be28f131e245f18833819206ac5d647e78ae231bca0d87e68f131e245f580c9175a217c5f485c503422cfc0d38b2329c659645cd4789973603245d68317164650040b2944b2456170ca0d8be88dab15b426b963d229a541a350c81312250c5e06481a71759063e406838f2c7503ce38a844d2a66553a064c0f301922f940c7885b17d50326350831717ce03245f183331646021c9ed46a1a7ca1a8218bc0f3031e21645f5418f831e03cc0648317144a2e6a350c18f01922f8c07985f50ade2f9c4368be50bee136ca0d418f81e6)))) (q (q (ReplayFast.packedGroup 6 0x32c0c8488f904217ac1eb850d02de50ba079c5552a39032606480f28f131f042b7949286c70f4c52d8a5914d22974265879107b64462064c363010e0324518470d95f61e44587445395e61e4458340c9835603221e5d08520e209b480e436393de0684064c36301e6032450883cb146210060d189ee87970f4c1ea80c51462160450e84f10352110489b89e886c71e2407980c9142228842b7870d14da0d8c0cf85f912de27bc06e93dd14010d8e536856f0bf225bc06e836324824f7452943638ade17e4209896f243a4e241b18a8f14f50d8e4b7921d271225c490283cb002a0094011801d0b825814548836314de2aa4a458aa486c70ccc2e0850312f624944b9926b12da25bc94b856f0bc21f0c976811726f24aec4ae9227077253ec17f820f08020d8c229888e94f72a8453b8a5d15f6522c9698af68e1b1e2407980c914421c342c3952d14da452c526470d93d203cc2b78a1114421e2453685f912de03748a5833324821c32536c4d514711c36386878914da29ec584948b160d29b6079856f1422288426a85f912f6249491b8a6d142203cc2b78a2109aa17e44bd8925246e572c54d470d81e62844064838d101a0d7c1e9870c8f13288450880c901e62a541af83d3152e2914406838d0e1b47cc3c387910e1a1e2254bc3d307ae177442d8ac7149a15bc3e0914b0d224a0426685c115da4e045724a95952a032427b8a30952b06a45184a91949e29a4a458a6a8e1b15eca7f44f787a600541ea801d0b021c3427b8a9094eb161c5f240f381e628fa064cadd019218f608785d507a61ee429640c9952a0324079888901922b7454a8a970c7a522c578808714ed18f656e8a9501922a5c510863d15b22b6c26a8afd010e29d257ed46312de48749c4948b15c118f657e85c114222a540648add152e288457e84d10c7a17cc4bd89252df228e257ec0c914612a5e0798a2115fe2c1457a84d528c625bc06e921d2bf62c34a458a7d1b92032c54b4ae789fe4fd256ec0c901e62a5444540c9952a28e40798a3f1422032450c85730cf22bf419992fb1499032650880f30352032456e8a5906662b9ca45961914e92b9e0d48a5915ba2b7cb4f81a314e9032654a8a11034606a42e880f314423be42f383d70a1a20542de815f13d20ff41e9857513de4904465896d127228fc51c8333296219e426980ed084a1fbc74d851501912a5650880f314422a5450c8ae70352068c849949113d228fc50e89ef099611342ba85e707ae174428688150b7a057c1af83d3248252c446480ed127e1a2474d87890b8e0f6c1f8509383523be64f48a3f148a5a7c4f74ae78ba2179c1af83d307ae1434573949109ea125c0be957e95fb06a44f44ae781e6068c51f8a1d0bde03144f74a95952a2862567ca930fcd2a660979284952b28c451084d10ada28442fc897b124a280c4fc4a93821e597a548c09308812a3e2bd95c295030594b574a6187424b82528c5792b851c361e983d50b0213dc960468b8aca1a2a079c70d01e6219452640f381e628444fc88430c3218743998a210e2a18741af802304aa09241e1909293c3558c998470d81e6284234cc0910d4e55da079c69913d206a40798a308cd7172455640f3944203cc5288a6107a619ac540954914ee44844b7921d10da29ecafd8859150519ae0798a5114c21c3433595bb0226480c06e896f22420f4cacd87e68e1b28840798a5114c23664a2584d513c21704386466b82ca17bc1e98b0f2a9219acaf64a61901a171454789ef02ca48a4530811d0cd62aa2547d5bb022627bc530c5c5071a20340b29203283e232448792052bc20db2528c0f30d3228845278a8f0b8a2944aa08a610bed29460b2896f01ba06440658a50951f1a640798a4f14d22a3c6cc885914d503ce34c80f3151627a2530ca5909921354a238a6081e71a641af8a210c3a18845488829101a209c0cf8a6b22b2176c52d80f314a12a462f6869906be18743108a91161e29a441393ed154a4bd44ed9247152616fc8ac4a93944217dc26a89e117ed2a4634c8a2107a655240cf8a6b14ba204c547946312de4874aa78a50951f288426a89e114c12a2e09195ba93c3288426884c9159e511c56f470d87a62bccaa48b068d332a2c51086990e1a293440689e1151e04540b288b724562a52547c80d14f215c4afc93d293c3143434c882906be2a2c2f38a210ba255fc0af85830e1a29341e989e1151e29dc0bd8526951f44cc38388790a522bca4f0c5c910f227bcaed8a388e1b1884545835f0c3a1a644148827071a28848ac85bf0ba2175c2ed870d16062bec57792d3155255d42c28ae11df2489c9fb813b27091c365108a8b0c420d7c30e86991052209c8ac85d70ba2176c1c6880d0e1a2bc457393a9154655d42c28ad907fa0f6c2658a95101a0d7c51083d30c3a008c30c871526b21ccc12a9507050e426a386c62106be1874414882722b2175c2e895b90bb60e3440693d325a64a044b789710a821f243e2921d240a211caa795fb0e1a2784b1e8a9e93c325ec49283b512e649ac49c87e3079655d42c289e1151e2a44973813b27ee2a4a34cca2115160d7c30e862115fa525c40986991502209c8ac85d10bb62c0457680f315311a6657e869913dd57e64b7921d2a9e29b234cc3d32a92525c4098a21034656e434c89dd12f6553c97a95fb2c16) (q (ReplayFast.packedGroup 6 0xa7c06084b70b7f06641df83a90b1b219c15e44b796822ebc5ce838d1dd9109e1df82bd096e06641df85ab0b52169c51487730ebe12fc874940b015a109c4308d2e884f36c42e881ad0bae060c2ed85bf0b1a15b42fa8973127230a43f3856d07f6135c1ed842700e20d049f7458d8bb63f1a25bc199077e17440d685d70bba176c2df85a71a86587c51480c10756214c42a84b7097e43a4a058549081601a405683f303ce317c3b488611b6216347e3cbc31772483c59c458d8ada17d44b780dd0fce3f1c1ed84d721fa163488a4db18ba2176c5e68b41241e2fba62fc2bf11160d6c401878718be2f345df87e717da2dcc1ed84d920ce445c149909698bf317c7ee85f5224215b46d84fdd92de03747e3cb3b2db62e0a62fc7e70aca317a25bc1830bba176c2e885a50bd212dc3b9916114461404445836f237e19242004f41856e07144f04f378a1659da799c01d0046035a794c56725353c96a05920708ba5a3278cc5870122481a77cc5db27e93726051818102fa061454b85bc86eb587c1ba8dc89d7f107ca384e938bd2153c25d85bc9bb3040c6e8d61f02ba2c3cb464dc986362c3cace4daf815a035a6a6c96d24d64baa6a5c3b923ca211a6a1c76f195934beacf83a89a5b176c24d4cd18032007c06b4be597ca117406b4cad877e0af25f2c06500d217ec5f24c5f8b8617d43f3896f0d1603745c096db167130be6d7850098532cec0438bd097cb17a44298560961f005c0108023014645e2586c7d50fa20eaa1bbc37906ed2c26af98f8e960f05d4a1b4b03a4322d1a580c79123f92bfe0d1845095fb55f402b4af1942228e415489f895cb00e49b44adf851e4d8a56ec39f22fd1ea62ec87a8951f17245474adb8aee501a56cc0ad2acd26b631a89ac95af4e04b1c468b8b861a2a52fc02314bd13de0d484f68e3f116c38f4ad18c6a46c2111c2232b4d11461eb8450958f55e402b45078166141a3d7c5d30f5d2b0e9878056956b464c30a91bc87e3171c1f84aa990423afa0b6c5d902d92a962ec96e09547045cb3e4a9b867e350a0eed31d03b92a5e28692168f532b443d443698b520da254ac00d26892a4619f8d2c951f15a493140778ad601da542c5e9272d29ee614968494db05e46a64a698b8e4d6a52fc0212875294e2ec8ac688a3114402b4a018ada5bca4abc1650b8a0e34b7a4739827601fa200c5db0bae465a1f3c73917150d8e31a91a88407080c1b19139041a082c794436384063c94829820f20b9080e101836303ea07dc7a0436384063ccc0fe90ae840707cc0fd81f91e6d07ae10181eb1fba07cc0fd902c84070d8c10181ff040e415a1b1d00d2016083480841eb83d607c4a9940f3899a2f6a06fc49b09fe0f9c24e40c98bba34440d6405781e6032406f81ab00ad04ce3c887e681e728440998a310352294c668882114a203cc52980c901be29144f485e70666255c526839118bd03ce1b180f30192037c02b8087158503ce1d680f314a50d8e9ae8a5280af015c51841338192021c06f40c981920d8c099840115690d8e4f781a1080204cc4f785ed2a3a2c0406f8a0114be15dc561833306c62a8c3e1811714d229b4578948d13624a5c90e927316060e7c6564a6d8bda547458083d30bae14b4ac7878710425b1c6ec8b0294d3297c55187c315860ccc58080ed2932043c578436393de008c00e836294bb1e44a78413393de06840994a598f86045c4ae4527a4920bac2934a2185c20b8c29649578fce1e444ab413393de04cc5294a01833e27ba099c0df0fc617b4a8e85ef026622121b1c0d924b104ce410958f0bae223ca45862101be1f8c30887bd1042563c2df856f0bea572c4b9896d0bde28841e983d5033e04cc2668a010a9a157c92a888b0dfa1d743ac96eb087e0d8c56b8a9d265a2b7a500c39f02ea008c00e80d9033904ce5768a9f14b651a45724109859a0cf46e840df81be29644f740df8212037c50841098356042206fc0df0266293206fc109147e037cac6811301922884504935d148a201c45b89f881bf037c50041338212218c51f40df93f2007430c81e70046296406f83ad147e04242c185e70192288430e8621004a032c52e82d9074609547f08fc71f9a0be40e582931fca2a147f8835b0e661f440994a5d9442032c1d681092bba007430c81e70046296406f81090c3a1ccc1d58ff11f8e0a4c66891571f9904260848a3094b30424b0041c1838230ba4f9c80725e10c5e10682071e3104260848a3f143a0c5c51c8a21099a11344f989ef10da29144db896f01ba251c4fc80cb27c253f24f9c0c9141228844308a4d0bda13342e185f712de487452e8957aa3a291218bca21143a13340648a090bde0f4c30e86110e6a13f44ab8a450de21b6488a8a59149a21944108a1113e60c5c53485d72b1d29a6acd81ac93e70f4c1ea946307b625d450c89a10b0a10fc33786a70ea20ac44f94a598b863a4a4abca21143a0f4caa4831710b22934266946312de251c38393df0a7a352c4fc4109947e27e408489ef14420f4c4ab8a452a920c5c52c8d2f149929664478a5292af04244f78a53144227e44ab8a58821304245294a5d96b249cc500410987ae1434ae2810913d215c452293d312de48745ac8a0124e629664478a4c821329142f683d315164fb45268a010f964a042b281090fcd294e0648a088323) (ReplayFast.packedGroup 6 0x1fa467988eb83f6562c72e472d80fa390411482e91d1a0b9c7198f2322ea191c16d8e7f1d0e39dc739882d13591c4e32b903489c318bc0f886570d090f0614696c8861f19741e0407d80fa138415e84e10ed20c3a31bc50b0c6d01f6270807d078a39d21f9c5b50b4a062203ece7700fa0fca1e0c50f0a1a18eca20407d879201f42d8854f1cf600845c384c0861f2c3473b407d80fa39741878e890cce39dc3af872d0d7e2c32187c5b10a9e1bf4187818b07920f043899161097e036a389c3c107921c4c74282b98ede0ae2389c54f0b621bf42638e2307820f248b082bf1d021cd42518cbe87830f2437e807d1cba0c842d8854f03d2087410f8e850ca633a439a873d0e6e3a0474383c1098e32f21e0c5b30aa2151401085fd10ae2224443883d10050c3e37e830f07922f92187c8eb19de0c3c6f78205078233c466187130e1633f4674876f1d090f061878def040a33bc37e807d1cba16cc2a88857078232b4742876f2b5a4ef463a8c7d0e163202656c30f1bde08146778653230233a2187c8eb19de1bf403e8e5d064206fc2d9855100c2562cac486611d0a081c656830f10ad32b673b8cf119861c2c6568cfc99df01f472e821f1d0a07a410e865319d21cd439e87371d023a1c65ec54f0a8a17f427e84ff090e1112475c8eb1cf52f962d8854f170e12fa475c6fd0b62153c475807d1cba0c840df8be51d0a194c6778cbd0e0e34bc030821d2b120c3e187951b05d934be1038ce98c5e39dc2858ce8997b3a14103807d1cba32f410e8def004200bc71192f300a6234c45480d099df2f947428653040e18bc73b807d1cba142c38a8709197e0874674cdef005e4bcc46e896b0d061a143f48413084610847468e811cfe50742438b0c997f081c73b8cef195b1da45864be580fa3974330821f0ede562c6f782052b0232fa475c021098d236e1cf88848c6f104c21084231cfe58ac7404633884233a21dfc21d2b0d01f60f6850b195a236c45083bf0c7218cc31b862f1cfe3a1c7468e8507f2550c7028def0066015403e807b082604ec0268e32877f39ec1df802109c30fcc73b43bf9cee0efc1f9c26d1cdd0efe2708cad07e639fc01d8e231cf60efc5f244e19c4601646978e051bde13846a843f39a8623744b588db114207b4285804907e63a046c18e852a864dac6f78413005e015439c8d5087e7012428588eb09123a14b2483f30cae3a3420987e90d0d360e28583f91d0e012432b87430d0a1a0c20987e927f23a326a8c1811c6532b6656850b0c7218cc73f8e8707f2350e7028d2f84f239da656d2e9006e00cc71981811c09324e42a8882985300f4286851101465a925f2c2b7057a08dc742862f03da399c3af8e88975b2c3472b82691c812c3613d82611d0d271671b813b1be922be71a813b1be11c6e2a28d8289c307bc017813b2b324ba21c0c3df07021382364c6592ada5bc438d460591be01ea2dfc605113912ee25184b7aada239445780cc884f107c2348b550d4a2ee21bcc25b1f4d0dd61ba83791eee09a47c5437984fe09ac83543759f2a41d413390be81930324137827704ba4082064c0c91ee209647c240c984be09c47b1402194520efc01080c92e260da63af82bc819328a40108d4303320efc06481ad09d617ec792875f195903265148021080a109c6a181992c3e17a41df81a90b0e032425a877322c20de4048844506d246acab991971b2e19244e2884111150da658686c88193161c78c91891e49008621381991e66350c51485e9077e0da401085ef035a0324586858906ea0de425b88512ae60ea41d5840b069a36946d09152896f0da401085ef0b7e06641df8a290bd2109c0d680c9161a16241ba83792c3e12dc2a785b509760ea41d580ab23122eb47268dc8975b06641df80c9161a350c1b480210bde06b42c48a2906ea17a42138379096e153c25d83ab069a200c1d487872c3e57dc93380ed132a1f9a2dfc7730a0112ee42a88611aa112de2b085bd00d206521bcc553024e2eb41d5816f202d0dd62f485b1238903260cc961f06d20efc01085ef06ea0ea4442816f103630a42f780c886eb0664b0f8369077e00842f781ad084e28a42f4885310aa21446568773015616c42dc845d0976035c032856102a602fc0c440ab897e02ac7494369884e066451483bf06d20dd41bc82bd10a2215422a87730156324a1bcc3a9111222140b787a886eb28a422a8427077e066427382bd0ed21d7ca6f4369877e0da443c82bc86d306641df8427035a16241b483a3175a0d346ec436983320efc0d68589161a109c6a18379069a3694093839d100612dc40d8375110e06043b48368896f05bc0cc83bf035a28a422a961f0bd23cdc25b92a52312372477c44b7877e05bc514842707ba0af21bcc199077e0eac43082bc804306641df842700420eac1d1816f06f206b4b0f81031a222c3c05f4379945221447498855033217f425f85b117c900860cc8f33077e28a425b85bf0bfa32b43b4875f1a5e16dc1bc954721d200840518f4122a534be0b78cad0ebe0e74213819914520efc749959f28aa12fa62fc60b0c1a1caa2dfc4b7073a06641df81ad0b7e22142c4834d0206049c21381991ba116fe0cc961f077e12dc0b7839d103616fc4ac8c298b42567a2dfc3bf2af512de0cc83bf075212dc42d82bc896f16fc5f88199077e))) (q (ReplayFast.packedGroup 6 0x39768428259217539561ea83d7097e015a591cb231caa397412d82752041397681782692025395659194bf04f6580a726c22f2b6939067208e4d1f1209d47ce4e4d84fe09cc8584e41a1523e6c13b90e29c670b4c8d04e1390363bd23d2c4bf271a5154260478190360b543d287810f09171e2e38f289c17382c819907b04b242a2705ce0b20d209b480a4e0b84c2096c812424b8d76092a703d4b91c0e3eac12e908c9c0f09cc12d8f8686f30de474b8e0b04ce39c21bcc3791cf209cc703437984ba096c709437586ea38cc720825d06f13906719908904e63e12719c27504ee097c7bd4e238516413a131c50b28010326064826297c7204c1249703290117562ea852c84c7098c711827d17c5388e7b282651eed3816409816529b649026f7c16526364f726ecd2c5098d374630593468d5719043554dc982de0e1214dc0c1048e0a6a2bfc57f0fcd36c6334958a9b4b2d7426d8b5486a30d441a780989b430494a104d9785aa1e126c1c4db2665098e064902f20ea098c7ca4d59876e246c4918c35a43a491c9a74aa3a4d62a8c0768ada937b0c9c4de87f282f3094ca2a825102f216f2608cc13182230d2536c25114da094a61ac32f064630d26a8c0af0339022e1aa808a99bb05944ce83b4998f177489e4b07873e2c1a06cc0ad01b1304e6638c1318223062663cd51198e0cb466e4d51864a30446664d438ebe215a69ac6471e46121c69a48df80f6237caac4d35a30a45d411584469a5f182c8e84cff83fa0a4c67f479f8f3e1e1267fc02b2d8933f6024840085af0b5c3c24cf38ba633d2634c0551096108c01691d698c33184a5985650ad631a2218c4310b1533c639b883499df076418e4ce987aa015c7998725098d330e8a6882e997f004404b4cbd80b2195c1459276995b243448d4c7d8b9248223c7c813076a48443c7892298eb31d439d87471dfd31d678487411df5313e1ac880298930d5c34e4be58a1e142c5f24c4785ea20f4b5d4c158a1e14441b8830505b1073e14681ce97cb20f43de4b0d80b25aa24d6c2771db124ce4998f00934f38f478585151ded24ce78587e91d850f8e14683e292170be45c548b9905a3c1a44bc5b10a1616949f391850866126a3cec1bb0a1e143436286470c491c4e0fb87128e731afc321883d0de518de329862b041a1fa48ce43e383e60be40e7c659039d0f862fe888486771fa417c8b8c80fb01f40c0873880fb39dc1f1839107c62f9471987391cee0f84737807d1c8216d42d9850b04ea0e3c74383f91cfe0cec16d82e9070e3a3428a8d5e867739dc1f18be500fa39041c78e330b6a16cc2a985451cea18dc74295a31bde057409d833b0f3a30ea31bc7390a160f847378e7717ca01f47208c7504ea3a1c1fc8e7f03d20f8c41481b70a9e1514337862d0c6e30a410b8e231cba195c38988e712d6225c209843f0d0a122c39a86f6912f31d40f483e11cde01f472081b70e7230a471182171cba1c4c470892b0a1639dc13a8e8707f239fc1f18829112e1074740848b0ece1bda44bc7390a160f847378e7717ca01f472082751d0e0fe473f83e3071e38cc2da85b31ab22b443cec38705c63a3231bc66f1cea38cc03e8e410aa615146f7815d0e5a04ec31b8c4687c739dc1f08e6f182a38cc39c807d1c82142c1fc8e7f07c60b6c1748e73135a3a321f1c73900fa39048e18be51cee0f8473785510aa639d41d783e305c639cc3ce82171cba0c6c17c883d1a691e7671983e317ca39dc1f08e6f1cea0ebc2a985451bde057409d883d189d0f8e73b83e11cde39d41d787390a160fe473f807d1c82470c5f28e330aa6151474683e30a2a18d4624815d03d21ce41f08e6f00fa39040db8c292b46085c7118e851cba1fa438989a70f390f8e7468e750e7216cc28585510b4a151409d8def07c639fc1fc954310823a1440187e917f50f8e5868e8c86771ce403e8e411cee20b4743850b07f239fc28a8039238607a441480fb1172225c499890b07c60cec23087e90dee1d847424c7587c239bc73b873900fa39048e18c1584ea3a1a5f2c3c31cf51ce61f08e6f1cee09cc702472d8a16153c2a28445088e12249f345bf816e0fca1f0c07d1c8216d42d283e105d616fc319c81f031116fe3968def00fa39041f082eb1c6600b40f48213044e08ac72e8e751d0a015432b85bf1cfe108439c889d130a074c17c82e31ce516fe02a807d1c820bac719802d0a16461420982e30e7216fc73943e18e5a01f4720850b0a9e151474683e10c6607a410982270456397473a8e850c561fa45f293e7230a111c24384891cee3a1c13f8e0497cb3a1432b8def00aa01f47208e7f08421a1c4c3898503a60be41708e728c6701f4720804b1d1a37bc2a785510a8a45d417381c71cfe39d43208e85100611143f482110c650f86719807d1c820f8473a822722ea39fc586c51511d7142c3f343e18e5a37bc719802d00fa390428585530a8a0c8409d815d11d607a4109822b1cba3a1402a86570c561fa41f08e7f230a104ca3b48eb8e5a37bc09d807d1c82142c8ba8e7f0a2a30540fc82111cba3954742472d8e5a39d403e8e41045216cc2a885a50a8a2c341758e8d1e46568c30586471d0a200c73b88411d0e1fa441688eb19fd2c36719872d1cea01f472082290a1615442a28f232b4645d4305864b1d0a39fc74688030a2a) (q (ReplayFast.packedGroup 6 0x1a425f81a101b540ee882903b04fa3e8a9b5c1a101ad4da67679346a6c74214132903aa6bb403c132904e97cf027c5f341578cae1a0a0a4c157029215828c9cb5d23262ec29acc64d26b14d6e0a881ac9f8b14a49f34e238bda50d222fc12903390a1e0c2845f268d0a161438fcb050a3f12143c2871c451abe32e86410d5d4b46968824499cb01046725359809e14a41fb534f8aa24d1a832c5bf1c213fd683290610a2a3fd29a4c6b722953fb60cc81ac9cf32cbc5ad808716bd2b667718ec90a2a38da217ce7905120a1c7f6406180c200f4217467195b243e2270c63900760f7c33884e08877108421d5347830a05f42de53458376454c8ad4b9b88462e6a99fc5db19e924ae2ed894c8003261c4c489851256074400083de844b08949bd521380ba025a3adc43d0eb6484a99ed52b2a091d563aa93d6887700c4316942729aa55c2217c14d012e10bc21d94aa9cc700f473140f381e62f3a489c3c12de2244a99bc7372add4cce8d694d50d094cc6056894ca65b191c791531d813e4cb2188c3110cd1484e32e82312425303698e84db18194cb620e84690c5a229a5f3c62908da2f9a98ecbcf09ba2ee298dc64527a1464e1d69192a61f0b347b24c5198a2301a985c03d03114c1e28a9370a5ff13645e64c5198a2315a97dcb3716d2032c5d54ceb99d633da975c165119d4ba6aec8b2898472ce45a286791685307e60f80c518454b9e0628bd4a5c3483c5e652db8b962ab2931d263163526a68b989a89acb183c30d86f29ac71b344134d5f9abe358c3c88d64a5b344f4420915b16454a6e322919b25354b4601e93d4a58b5ad484952c18c1e51b2952c1910e2a517294dd1910de949de8af8b68a4c72d4403c8ba6a4af4874a9e8b68a29b573c5b444ed89da4534b394cefa15209bc81947df8fbe33ba929c2a1077549263e1811705fd48ae59882a9168535462f68d50a4331f0c19387f2a42f08643ba52098bb21bb4a4a97131e1a4fec42051fd94062dea0b9c173033947ce35d80550cb20a4c0e896f10e3147ae3f490bc901f0544407519d801e46728f2d253230d41f63f4907ca3a3548c59851c5864e52828d8c7c3064e1c0a8d4d55711cd26f68b691e5295119ee3e1867b056226f28d0d3c70775467622c93f4a32b3d0424a5193854a47c28c4c2a9260e45b28c0c3b51372444a636cc6d1765244e32c891286c700e41b1517b867e45ea6cbce5529d931263d88c4898230eb46084b0f801e2c3a411c8231b2d2f963218be48e731d4c39c4deb80ce37aa52fc01714bd1c7e276871ea2ff1c8438e872500ae18928b0c577266d020eb4f80829bd305bc6f44b9b83fa528a3e9c7d3232915662ac8b9a94b315dc52c43159282111a0ecc1d9062945362ad87d9273d452e25186c9852e1b22057c1751042496405783488b9b466c2e647bb8f765092169c2d302e13a267448b44a1cb17a43ef97049e330f541eb8f189fc7439483d82951fc504c609881d70635250e4a1846ea2730ac4197928ea25b46bc8965137a2a64f8a899c7d324d2454c9b7511999ea20948a992692e09445e90883b50a8214cc96d5115865e5af2875c7d50686200a84dc32f054a0eea84bc4c100ad3e1e36c8f86a1274644379507584be2ab2833c2a10f3141762c390eaa0b70a845bd40818bfe535404047cf865e4b4227dd21f09f51e7e40d87cf05aa1e7a776c3251dd9415e2739342a087153c8ae5031a6921d42817d12112de40b690e95cf16f1391e7239120a043529c28d501785521e62809c709100e54ea7bdc56b1ef54046384953a9aef1c948f443b185560ec2636cd7717e91a6e305869b18d9402e1508b768117041c045431f87420c7a7f8c5cf1fcb139c9924fe1864a569495d4fdd8fba20841ce8d42863f04bc18f92589f8f13549aa4fb3846a087c7cec7dd07424cf26e6c7dd074237326becd7d24a937366e688569f1f3f5492b906a9afb0e7c2af93928337194c0cd4ce987ae33a21d8c323076135d6a1480da9adb08c44014d699ad235f46b48d6d1ad2134c6ba4f8789b61d327c2d2bb25b248da7bdc32525fe4aea7bbc7c1267d3dce08a961a9ee3204ca7a4dcd902a222a68fc7d90631346668f8f711b9a1c2468c4d1f9a3e375a7b8c7150e0e34727b7cddd09f93d962db85b907053d761e18f5c9ec715bc2e2880d071a0ecc48e891f124648144b69247106a1fcc3a185f295f716a42db849695f32bec57c80269ebb0f2485b4cad831e32b45014f418dca4e52794d1eb2d8d3c96320864b10053c6626380569e0f13ccb66431f859a208418f4eff8fa2215a77dc55f0a9a0d5c35188029ddb15c41da8e8d2751310e3848c429d1b1644b744e898e120aa49cd48c7864e231a380c80727e217142b8920b27a64a044b789710f8a1f2490e9205108e2ab431886b70e013a1e90a8e85864a4c2a208c4111d0a40f413f8f6e9d0b09ec13e8fa488233ecc825827922150c4eadb8c38861b0c44189841086170c34185841093e3173c67a4927836e06e4a81892713e139be0f8905a827b15c409e4e5d9cba39bc136826f1f5539bea9490c29cbb410c81882731ee50f2e1e58e6f04c23972737ce6f20753a061a791c29cff015432b94d69cf715242a5866c9cf3422c1478fca9cef3d74788813b1f1139d640d83869ce742e47c7826720dd39be1e5825b2055) (ReplayFast.packedGroup 6 0x53fe2b285c129fd4ee626184c508b6156c20592392955387e8a2971301821bf470f8a04a4870bd4ad190ea9b371a9c6cd405b900e15ac281832528a24ee4921926526da016c32d80ef01e2058cb549034a8db0e3427650f3a1e651b2a20d4412711268e4d192e499bb17141c68cdca9570d5ca5550318f0e20b4818442988522212898d54f226212c2086c10d128246aa804d3512db2275c3c3926b2a2e336a7e1c18d1f7f17740b7881b10da0b341a187ad2b3e589489e49af87fa13442b68115135e54fa7dec27504be421c84687e920f5055e0fd815695972b2c80482951f792b2e14b82931f7d132e56584ca9eb309a47df4f519eb23d4413f8fc29eb309ec13c8f58aaab096c7ad85151efd550613982671fee1454837553b84ce41b2a99c0ad28aa455c2de411b86f6046a295c2e30a550c4e1898b228a4f45d4293552d8b8a201c4e6882ea5ff30345df92ff17d91a460438690aa432e24a908b40aa571324080408f8d3e091454a808e8d231a442e18b3aaa532fcc5929683168133ae6758b5aaa4359e45ce551d968a2ccc5a48993166935d600d8f331ae9541e0438b468aff03b4087857e8d232d243488b34a5cf4b9c5fe400b81e203bc0054cb989b62db2555caab197153fe36c8cc32a092a8e551944e935326a412a54fb85ca3d94a60837e99f3022467c54f987aa0f5c02b8f332d2951f617a80e705dd31363e1897328fa3132a78cb1316c62d7c5979675169d0cd619a8329171953b62e087e6a5c34b845a054e7810e2fc2a72cb9d1742538e0438b34a9bf021c5925295a52a1f9aa6dc1ab1649535e26084c308164752675cceb16e529762b48a5c99d70a9c5f64c7f99d631fa643cc87010e3402a6ac0871621533e59980c517054b9e9738b4895572aac638545b9e662b1a8f2c2f528b60bc2616c571022a30b4a71452b85c24794295545b85c2516aa60c4951c7e125aa5fc277217532fe00c8cbe8bb31764b6e542d8ab64952083c107285952e63d882f4a96721845d94acb95962e9aa58d185009a0bba971c1bd25c5346628a8d1899e7142c67948f589ba19e447a544395ca435268fc2d11a3d50b60e182f4989b25cc4b6832d285a4bb25cdc5cf189914de39e8b9a8443116429b406184420182878c0432885159e2b390f08f6b0cb43da4979865e25e221dc20f08754cde314933699cb085c672531b89224c6a88cc5e9223144ce2a89132815702ac2614e7f83fa39fa6f4c5dd1bd102be2f680ae9a6b34d49f34c6983fa31a265ec1f7197952ae41188371005529eae78c2aa947170c3cc4fe18ae23f829afc4d7174d37e6a7c8df926f14bd69af92f487bb176c1ee54a19a622f6261ac791126d05ceae68173049d27364e18c35139952661508d58a92f0edc40cc91b1032037490e85930b2255aa5f1c7c117c6164c3485493a2421f9aa48c5290fcd2896b6987e682330dac29a8119144a24daa40cffd219a145486a54778f0e24da868c5c10db6434489051ffa3fe2a1a49bc5c5126d063e0b2818e9dfb1b6c77e4937926e539aa38c5930b222434a2b47e5a016255a09bc1370fca22ea54cc3a1153151be5a396b717f551b60e59058a8bb0ca45bf53c18faa049c1a6831aa71f4f049c7545380c64572699c5e71a65511e08787e698bb31746384d27908e212440388130f96349a733c03b1ccd0db6409836c9fcb15444014d3389e20442626cfe50ea6415a625cc4b10f231324bcc13512f20ca46994beb97d62ecaa20c8132e054b1628592c4a8774814a1045e18bc25302930cd37123e4eb23dac7c30f69479e91b91e729f9233e36d82af132e233c2c99260a86f575c3f34c0babae302a975c6150c2e209a62ecc5d018a303a276c11525d50fa61f484eca86b13d456187531ca950be97882a12c414ee62f187cb277249ca83ad07506d94a8e9519388a5274a4c88950218b924082a13c2a1162950964bc8c129933575c64c54218b925ae2523c5c9148d01e65e1807916514ba69748b108497014c125541f89b62ea2a0ecb5323d22d5a881d3952205361e3058d869df303d477c4d958c8e1be2079c0f317d9132e2658d949b0f185437c44cb8996135c2668d86a80f420c7fc851521194ecea299026a207440c7a3842121f94a6612e8fa2a12f0f541eb909695c717745714fa1814e4a62137ce491d2a09bc7084f5f81464eca6cec5dd1f1d362e7af8fa10a2a3eaa265cd8b09963672263c063098d50062a9815c9f1f06240b481ac8d5b1ab4ad6442f885e3e3a9fec067033259ba2a3c1990a8d4f8e10c843d0082377a356c6612b0a01b435650d78cce435a0f1c60b0c1a56ac0f142b3851a0acc1e04f69884251bc75349bfa10a54847d1405f80be26fa142c285299d1d6e02a8f6885bb01043ad843d09fe025c90982dca7c315f42c29184a33316a48cc53c38b524f0a9efc5ab27f91ab603586aca7a30be475949c5938a3ae29e3d07b21c6099481953a98bb6062452f85b512994e7e22a9554a7374104132908aa72f019ca725395a72a43fc2118f44a72b107420f8f48a07b40f488553859e3a3d2c1328f2ea6c74d8c88241e1a10240e413290f883bf07840ef860b001a071a7e0cfeb1eae09f47e0536f84fa3e7a718c1df03c2005c718535da6ba418a81ed03d04ca421a7e5cfc104ca3f2a04dc09b29c901a6a2a80ad26d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74011805729d625bc90e935112f62494ae1854b0c42188c308833325562934504917f24a9005600a8a108047005402b83d32b3629440d6401d80ae294434c8015802a015c5288a30802b1d5c02b83d32b36068400a8087149d005602b95c307aa06841eb897312da1d5c2b783d3002a0094011801d15261e1c89382bb085229bc8f78a728853021c3ab43d787aa53ac3ab43d58eae00540128023003a068444742bb871e24da0cbc63d00af10a4308845100ae00541eb861d07aa008c22986f9032e13bc3d28e550ebe02fc1ba419785760eb422884532b62184430e86f90852497c3b584c9032e0e44b074197885217bc2288197002a0094011801d16162bb406281a314fd0aee22882bb1489114e21484510c3a184456194350de50aee15d84530852187430884510de62b0c2f98197147e10a42f78791018a068c53b44538852015c2778afe857710a422982bb286a10a443f8abe85770aec27b842900ae18741ea86190e56415a15dc2bb08a610a44358abe857710a40d182ba88a7118422984f78c22114430e86f10c42065c3de801500462ba412991112146099c05f8fb488a710a40cb805710ce13bc72a86fd08a621fc5628ac1159a2af49cc89531601114e27b842988a2065c02b83d708a628c43fd842915922b145608abf0f221a2c55e850d1306221234cc197111517ce0cb813315d510a62288a450a1a1d5c3fd8a3108521f9c3c8856f00ae4f4c3d8896f12e22a7c90e920526a2581c57792a1156110a62868a310eae15bc34c805707ae10a472a94cd099217cc4b7921d26a21c340998a310d3215bc72a84c90be625cc4b68971240a4b34b6389e90d162acc1a48aa093d32abc1a48a9c8e1b28c42288015004a008c00e8af90e1a1a2c570442988a611440cb842900ad257699e8f86911f021c53f47fb80ae14342298451032e0f54a3088848d3311442e085c515ed14360cb845308a2222a229ca3108a21a640cb88810c3a184422886990de614340cb87fb2bea223c26484530db62c145798ab728c620341c7943b12e1114e2e28451032e25745828af3156e114ca31880d198525760cb8a3f0b8a15bc2f98971240a2a1c50447fb8d32008c00a80bf0c3a184422886f307922a2a3e6c7e921a91a66286861108a2015c00a83d70c3a008c3fd94cd04a61a6405f86f90f991fee34c8a190eae1f9c9be8a1c8f9b1d7c1ba469980ae13a484b81a11e65143652284518d32015c3e6850d09de1142286c6990a1a516a3e6cafd0d3214340cb87cd14fa29dc5398a83282e29e23e6c50d149a1a643e68a3115fa366450447cd899211423e3c3c916451a6657e850d032e28fc52687e714124e244ed924722425802286c85f0d32216c51882bd291627bc42d885f15e200740128afd00460054ade88151422015c2f4850d07ae17742de8afd032e0f4c9a3817b010e0dd457a8ab9107a0e2c7fd4757832e28fa34cc85f0bde219ca4581a905761d5c57e87c70d311d5e0cb8a5b14c603145274699832e2fac51f89ef1a92282215dc0570c420f5430890571aea45720cbc2bb032e21e451842bb832e1a6415d80570ae21d5c3e6880714224f4c4b78971243a481442386fd1caa13a49788a1c8f9b293443081968eaf065c4368a448d331a644f441978c3a18440cb86f310b21774a2d883b22b1065e15d81970ed6132457887cd057a1d5c02b85e9002a0f5c2868025004600741ba95bd15c656c4b0a47cd832e1d5c15d876b245a00543088ac7038e0f4c30e80230a021a9c9ec947f15151dae84b8e55057a4e341ba47578bb62aea0cbc5290576065c57e875714220e2c504475780ae2bc42f483d307ae14340c0934710720af47fd87e6832f497c02b8ac30bb617a41e983d70a1a4ddc0c093470d320aec0d6852915e20f4c1eb850d07aa1d5c15e884f1e32065c8a387fb0fce291450883911ff51d5e44382bb8f9a21944ae87cd10e221943b5925f0bb60aec02b83d307aa44ec3ab8c1a8ed70f4c00a83d70c3a18444ae81c7158e1be437985db0ed6125a4aec1a112b91f3600a861d004627e43e680bf15151f3643287cc93f321c402b861d07aa008c308801d0df21bcca30936b13f11f360d087cc92bb0ad4a2d4699833e015c2f493ed0c42009434c8afd05b228e234cc1a912ba0f4c02b83d70c3a184434c85db1576125c27486f28d33257430e86110df22b1c34c8450958f1874011825313c11a663088015038e1a64a7c85009517094c1ba4a3986b2040c3d682f092bb0054011895d033e1f3405f49f980ae2b1c274909692bb2a2c67487c7003a008c06b88590c32015c2f493ed03ce27e430e861104a61bcc92f81a7111e0af41d18285112b41b413490c68f9b015ca2d84e908a11f1e4fc82a314710416acd81050bae142c2f5816f104246d40c447b18ade3ca4a7543ff82ee040c2ed8a5f27fe3442181c7b11e4a0bd217dd1f727a503be0d881b505f5002e02980ef005a4a5c28181170016225445688fb07fe0a2caa4830287ff23940299297019a1f1c4ae830307fe555a3e3c8fb11ca1f1c3e682cb05f6555e0fa81d0aa930bec3e382caaa7f20641da529b82de206c8da89588f571eacaa481690bda175c2858cc7103621b494d432b8bba2564195913ca9730714a5c5517865e15942e085f512f624944b79297022e3cfc1dc81f51189) (q (ReplayFast.packedGroup 6 0x2abe5808aaf218e096c8484aaf84ea2aba580d0f92102097c85b4aff84aa05d422f4afd8c8e469a564c5450a1e2b22169c2d302560e9257cc61508ae286257bc7750d462212579c6410ee92bae336862495cb25844204acda16e3e7c12e90808ceb18b420e86530ce92a9e32381b702fa06148c8952f212627bc8dc4a358c5a108473f4a33a3f635724adc5dd0f5a44f240cc52911110c460d38bb1062217bc02d431191120c440de8a38862322242c484f906222fb45668819071636146bd81030f5a0d64a3c8b8b248646ca40cc10311122fb40b78acd0bba06240c6881b0b1215543d68359227a0bd48e181c30ab24e949f285511ad90c4644484f9159a2fb42ee881915ca206c1eb8b8b06220c8408187ad031a344489e82f529da011c8e18559089e2fe46068aa690332b345f6888909f22fe440c83b7054234742bec5c128962e7a188c3b5244e20646eb42858afa1ecc8f282f105ea1a9c295405b95de2fb402d895a81530e44a17405b83522c9c579816f0ba228dc5fc8a3514662ec42c185e70a5221bc3f38bf70ad6201c0d18b43022a016c5c587d5059a0d0cb3180a901da042c142832f16ba31240988b75004e22dc5ed845d05420af41c890211d2a1e1c52785bc850b201c1c8911681532ec45198a37164e14a43f3886f17ee2d0c02d8b8b02de1744054818880b70454403856b064a4e8ca288e8700b622f457540a9964e2d0c08a886f17ee201c51a8bb10b061f54166834305da0c0c5ba88b717b656cc16682ed008e598c0b785e702622874013966f057a02ec05380a9227e0e44142938b0ff627141884af3973e2bcc57ac1a9164d2bce5d88bf910de2fdc29487e715e6068c5a14af38b920e344098165248213b4464890f240a41d24adcaef17622fe45fa8bed034606a45a18b2713a24ad4b6c96752c262d743c38b9f117a58dc07682a11a4a256c5c54af1a23a40243f34aef83562fb2576c39524692a8617182e115412bae0fa814291ff23fca6c4ae9858603b49444ae590b2069c5668ae183163f0a0cdc03903352b360cf8b42959320dc563ca5b10052b161c59304958731546e08d8d1b7a2744650425980fa2b0c12d82591c912b0e74a82611c892b0696c80a716452afe63f8c8329da3404a258cd4957b01140bf91b927492aee61c8ab792fe52ea559c2cd05dd2a9660b8ccb065a33da33ec67d107a0f245528ab3156e09dc55cc3c321f12ade7ae8ab384e609fc1e190c6954b19f441e864b2b660f2455283c31f3d2a961e18a9f953e3e32355c6610d552a7e13a8fac912b2a7c44a827304b63c3a54fcaa504e6099c54f4aa59cee096c7bc813b1eb52a7e834813b1fed225678882671e5919f61e491750cfa191c0e3804b0baa003c8e189592b2e2a843f3407980f22d7a33ec3c9154a56cc30695b510ee21d442f8871078e45d44148cc71de20f0c0c081a11526069c17882c3112a53c433e80870eae0ab45a1467d953e0ab433e90b6953f37546c08de72ad232ca33eca9f0cfa2acc1348ffd28864332559cff720de2b9483c4895a9e254a46f18ddb1afe32bc15688950d412ac687187e922152abe134906c953f2abc54f90d2955f096c13a909e954b331c1e48ce106e92a6e54d8aa504e609d47d78fb50a2a3d82550ce0715423fec6c5825d1ff214548414aa5a90209fc5844aa1aa82555458447578eae2a841348cdf23d642a2550d07920d21fa48394a9f84d241ca54ed33b017d2a6e7fd8d8b04ee401c880851522212a460c3965a95170594a2043ff8d96189200ac01507fd2a1e00a93b8811f005404745d9802a176206ac01501a92a0e00a94aa94ff005469943e9802a0fa253ec015268929e600a8e2288bf005422f4a77802a44da539c015232929be00a913294d7005488c4a63802a3d0252dc01524d1295600a92fc8fa700543e94961802a2582094c0150251156600a85588f4300543d04a51802a45ea33bc0150ced044600a8110949300545244a4f802a309a0b6c01502d9293600a927a948b0054b884a3f802a2a92518c015284526d600a89b4943b00545484837802a20da50cc0152769284600a91a49413005454d469f802a1a7a4fcc015285127be00a930293d3005491c47db802a1f6a40ec0151039077600a81dc934700548bc4953802a453a447c01522a51fee00a91548c4b00543124027802a009a3e6d3951e8d1dae12d95fc8eaf434c3e690b0840b09ec1028f4303da3caa102c20503de417a386cf252abd1bc6378904b04c2427a378c27b04d2407a34cc699040e39ba34cd00f03f640ca2b1d03b0ac609ec13f8f6c8c4742c431190d28c7b434c85e827f1f25188e0fd90588c43363c5d7461d8fa2222a0f5d59103d518662c488028c233a7498a8e348be739f47278e2a8b53084cad94563a09209e47d8453597161b7436d8d3e8a1b394472985bc81e703ccaf3850d09aa2f32286d5e7179113de3e887d50749114e2e288cf055e14d43cc445190425c02214c1bb036e52ea1ebc81b2e010f562b883d3a47a3a34743400b80165b6a15dc5a929c1065e00a81bb2909015e08e8565134500964088912804715c408a832507d6050a00ec117065a37e200ac197148a015c5288a310046015c2eb91592b86158c1e9959b0eae0054a75896f243a4d4400e8a6b10422a4c52a8787071a24da00ec0150eae) (ReplayFast.packedGroup 6 0x130425f875f0ea61d641ba96932c39193e43c85fb83462d12031c1a310ce06ac3278bb710e62ed440385fb026a2cdc08a8063175622dc5b4464f8346193c3e685fb10f22d1408a887317f6201c09a8b77116e018c5ee47cd8c9e17ec43983330f82068c3e68f731eee2d1a3e6c391168e58bc4e8464f8346219c4398bff072217ec43c8bfd066604d45a4811520b60eec48d80dd16f653f40318be08bf706a443c887310ce06ac2fd864f16591ae6ae987e68c9f2cac5949427221917ee0d48b1a8b9f01f4293c52704b609a475445279d2a097c76c44f586c2429a186d30f22e50656a5d876913c1018e32784f508aa551c2e78063264a125c3b487530852065453194bb0bf64612031c4f50c9e149c22a95470b9e1f348ae84c3081a1d7c3a987592276012403180bb0d72540c1868c548f9b028c27a864f0a4e11542e791672c3e006c668875f0ea61d646bc913b0d73018c121823f230a0ba4ae9464f89ea16048a284051b32111cb498b9a832b173c27a85e7032917ee2bc87a7279d149e22a85cf19d10c36b318026816b02ec05a430b822a22da15dc1a3166d0796037802681eb126c8b989e080c717ec0f284f50b9e03d418584f50b9e079407a82bb02f61da4a5d8063021e46740a240638ed252ec3b084f500c60c3499d8144861b11fc3b494bb08521d8437286eb0b9e13d42f384470a9e101c8cd8a4d1de9018e221843f00c6546a185c49b28aa278215dca5f031205bc9ef8769298903d68ba8499092e54642dc80f483cb068c43384f50356173c43c887308c21cd405d818102fa2eb404c81e522ea56cc29391c32b6a125489d82bb0c1a192c2d8864f061630444bc830d1e8a3c4c7a487cd1e9a14543f48db6861b179c9b89001061a3fd40fc8b12861716c4ad9864b0c4e18348e1852722ea02642f3835d05b60c2c3098ef10d724dc41d490008d733d147898f491e763c9c79787cd1e963d3401c81b50eee195c35c93828c9f3304129959e8c270b3466541e5975a05f40c080bb10ce06ac2e788730bce07942858e9b19b646d498d8613104a312a309c77d1ac6193a270d3c709c2405413d907e89c309841349036840b0df46b141e58302138417a84e118261bac309860f0c1a182c27a8bad0132060405e80bb0346219c0d585cf10f221cc2f393f919ce0bb453985b11b9e1f840f282051625373e16682550c9f0adc59144e198261bac309860f0c1a182c5d6817d030202f405d81a310ce13d40d585cf10f221cc23087350bce0c841ae864f0f0e4fe467382df14e60aec2d88ccb22760c2c2704ccb8b62179c1c38b711ec9138604c825519822c8c270829f1bae373a327c6eb0c1a173c43985e705e60b3412a8ccb164609948da876f0c9d304e5d68181017a02ec27a81ab0b9e21e443983f72b8e0d74609849508ae312e15b8c4a9baf498c6eb92c9077113867a28f491e4e1f342708f1c9baf1f9c58494b71749373e5da8bfb168e373c5ff4cc19bae33045da4dd787220e3c5c94c4b84a62c8a609c17d030202ec433887910e6179c37284830ed2304c1798be50f7a1df48dc4c138bce0b3412a8ccb04b24d1a608c09921be3cf487393071ffd2eb60c084f50356179c8ee8c13175a375c15b85e709ea30448ba88731895375e2f384f50302477460988730ede56d4625cc4b164537561388e451b7b395c13a8e4884e309c4136827b1d5109c676c82711d292eb62f384f50302477460985cf0b6212548ba8dbd04cb2eb403e8ed904ca39226dec1ab056e21cc6254c1387f21d8421f854f1823110c21f93210ab6017a4bccc13182250944bc4d8fa2e64d1a699ce6b1cda20b473248b98b6616c469988b91da5312e2f380a709ea173ca2a94c10092363c49581a301b60604129861b0c1a21e428587bd07ee06ec28880270aa618548ec8e3f0eea3c1c95895b52bd64afc7184195a8aa1e94261854f081a0654a99497992f2312a37dd4550df643a265fd141197e365a6ccc7592e25307e60f80ad09de179c2e88d8e8ef713bc2c095e9263e19dc0c0877b19b5363ea2a894d0a9e1e9260fc4ef0bce06eca2a84c1098615742ad854f081a1b2c37d951523b2003c05881a90ba221e45b889a32d0e29143af875306fa30e417381c506323044720442b97aa2d242158bfc9807307c6014a5d8fce2d2452e8b469b1b4e4498580948d33042c07f8026840b3c7c34c8d8d040a07f4108900c9b1b081478f8f1b03f63c526c2c4550dd62912589cb6116a22c4c5978b5f16c640244bb96d89b033ec413a8f9095e7191c5794d7f815a5274ae64d7b8d760284b444d798146019c0134d75806219d26b6c05523ae0f0263ec7e7132a2fc45f98c7d171134ce7818f010b7934766f98df10b791e6e74f879a939f1514a0043ff8cba0ffa1ccc81b073127264e488310e861d1c8d049c99392273c4b689250fde1d241dd4d038722445267bc2cd282918663ea861899d333a49c7809499d30174a29453181ba25bc46689491a0614c498c4ce186b6186266ac7db262d332e3c188268703107401a862d08d20e02661c7e7174e0f6c5d4406d80da53ba657d0b320d20a4c8294c55a73e079a613d35f175d305e5d784db1761288e51181ac96172ebc26a8baa933b0594501891b28e2267230ec61d28252c262e491e0960b15c46bc40eb81d6009a580c81b1b91))) (q (ReplayFast.packedGroup 6 0x3a82413c6430df21afc36086c30d8a1bdc4138c310a1606841e483170ece011c1719347149e17a476893cd1dc23a5c56f8e28949f0f241e1934706fe334a493cce3268d209e43d86f68f5f317c8d346a18d422ec415e8bb51dfa1bdc5d785c50f5e2cdc0c6891517251ebe30b82bd0d422ec45da8efd0dee176c4458887175e01f4738816921261ebc3f391ff253a2e4a350cbaf17621a844938b9316024a741cd8bb711122dfc3d588272b9d249e30b82bd0d42067c58d85dd175e249c40a88591766293c3f38c45821e4b0c3dc937f1f1d293e890896f252e41b40cc885507423f2483b8b7f052e1ed2493cbb1176e1f34a9e8827a8d61f9a350cbb1166e2ebc0d680871766216427c8bb7188a1f9a30bc2a105462ec21a8c27304b63df218bc3c90f8e52ec64c883d0d420d446c384930922544c3508351193a1f1c3b383c92976326441e8d87090621ec3b0952710d221fc3c386d30c2e2bb41e3970d1c164b4404c8211154a0634643952d1909084610883168c2f52ec6c386170c2a09646f688272a211a863e38c9d10f63264321883d07920964a5d8ded0f7a293c3be8493157a0f1cb5d435187921f1c64e8761193220f412c8ded0d42190c1a886f90bae46421a8c10f06a11a861e48ca686a3190c37286a123ba1e9c1768a6306a2249a653c17d297532763e38c99079252ec12c8ded0c8605f464bcc972322424c37a883b237132661e494bb078e385264bc83f09261bda647c0a3017637725d6c4fd1759323662f93d69917215ca098ef498bb41147d6827921f1316e038827f08d64e545dc48a388423a9c01888a298ab00e433a4c4b8e7a35d233bd0fb0cee437260fd09520fa423a609c71b0b2e200a608c4c901e6450497f4c0b9b4a2d6a604c67d2905301602f809298073b0c0fd8e6a95df17bc5774be1a2b616f20f2c5530a9e14440f247d98a92153403741e18fb2078257ccfd11f9609ec57c4bad81e62e6e9b18b9b04d209ec80e4b9ba13a09848244b139e2e09a47904af99eb23f42564d10b1e9608448714ac79f62099c84e4a738c8e557a537d0a1221e09848264a5da8aa0ddc4f946f18de240f2529cbc50dbe2ee2527d2c12cfd29167bc8f8904b63e6a51ac25b1f2527cea2a8ef5239e093a4e9cf511f81269600f8011017d1f663ec826904c241123ecd01904f6424200ec117077246c448d891f12464a5c4b6926b248e0bfc3f993d30c5600723d1c3b91236248c90e9247296a4852340c5710d020fba283cae30a0e2c0238fc05d1b1914c64e689f2889b113426680cb0a62064c6c9853f072d04b63e5812c8cef1fa487b43e98e3e142c2bd967321ca1f641f4867713a514961f2924f14a614943d184570c4925e62e189a487db13441f6954e921f46a40ea48cf8346328a439d2e3149d0c2e08e830a8ceb1cf433a48198c1a2be23f0d2e315911f369d088188f074b8c563470d85ce1c3208dc37d023517ce0188a3486cb0d942f942058f0608121ffc1bb07fd1dfe1ab94b8820f0d540834723808e3d7a350c1bd0efe1892327c333230117c61c888ce85bb08c416e45978aae29ba277d2e324e911e6065871522610c2e18585990b2e17c2185c5e30f9622eca274065a5e22f4200dc8790346006c60f85ef00ca13bc0628479100e018c0d4830a89df193c23c88070036307c0d18b3d0d422cc223cc87910e6068ca37806480370eb44218479034605bcacf887910e6068c03280630bde201400d80c5035213bc0548b4689df17bc062933509dd1a863e085ef00ca0314421887910e6068c03193870e2a275c4b681a925d20ccc88995d714b913be3e085ef1806323caea91132bae323200dc1a9003513065ee8ccf1689006e40288790346018c2f7801b09de0c2a00dc879034617bc0318805061621e443984790346018c03284c1104a16dc402816f0ba2006c26186fd108e275490292f117f5006e00d961f148a4f341ba8647297513060d4829f100a21e40d180630bde13049c389dd124a0ee419992e889831dcc40281a90ebe1da443c84790346018c2f784c106160dfc2db85d121d2130c00b8b0f2cde0b844f044c18ee606a43af85b7100a21e40d180630bde0084261830ba5d22f745a2830b16ed11e60d181a900ca21cc43c806308f22e84260806310f221cc03281a908f20e24a1f81651386243c391838d28664b3496d91f50d420db414f87870da60c84161824705e21dee0c083748e4721cc43c8bfa8983018c43c887300ca06a45a284798bde03143e0847918ba30142e5838d2bbe302c8fc44798bde031419984792a122d1a23cc3330bde031464e84792646326223cc7c125264d421fac3332645019603180650fce21cc1fa8bd30722462a1fac06310f22f42032c87900c611e40d484c118b6068c653811510e6372c40383f500ca22dc6e344c18352068c439887900c617bc2608ca918ba575cb6c44c18346018c59d81a9034621e403185ef20124ba223cc87310f2018c0d181a90bde11e4ae9878717a21f0426096d925d113066548c09192e0ccc1c6918087eb17bc6018d151a2e2bc46454065983e062c03185810e3e130422e806513a65874b4691e90ebe1d4c3918375164606040db864d27ce0fd43d3862480cb13042d884050e3e018c3b787610eb20dd459191e92cde5a4c0db804700ca1dea260c40509de) (q (ReplayFast.packedGroup 6 0x1e5a187c5b30b4a1b4c420850b000e4f9c326854f0aa215148ba91bf0366119c791844709e20f24a4d40fb9c42383470d80fb1c0507ee17c8d548367001c8ba86d3009e142c9f3864d036e143c28885510a8a173c0e88e090912029c7508027026233e4352821907fe3c141f38eac81f70be43f48d54806b15442a288031d923b8c75c8ed31c22399423687e903f633b2003c00705c20bac173854f0a8a06cc2338445265a06cc2a2854f000e0b9c17582e108ce11141148551100600d418780fb04fe09ac7648ee31d723b4c03e846d0fd245f467681fb1cc903ee00382e705d60b840d9846701f63b6419d826722fa01f2233c64109dd0cee00382e71d860b8475b8e6b05f215442a9831b05d6153c2a28445100624cc780822918063332187c00705d616cc2d28841036603ec17082e7006a15442a98e211c2238347078e171c3a099c416807d22fa0c6c70182f90a6a34fc99484671aaa38643f487711c3506ce07d8007036629cc148c1d11c2208f670e82751c1106ce2a88545000e0b9c17581b31006153c21f844501f607ac03e82e1006a071410b823d03a20a443ce41d183a226b474a41d184e609fc75441b381f607ac03e800705c20bac173804b006a16cc287854f0aa216942a295a30c820ffc22081c703a246fc352884103d601f40d985fd111506ce2da85b103563dbc1e18d7e81f70604003c0350b6a16cc2a785510aa61514003864b05c60ba407d81b3088a454418783f309ca50acad9807d070e173c7488e8f04321a9c04788af06c20c6c62091c51875099e13482671c390c3e00381b30a8a153c22280fb0b6a169474a822b0c6506ce00382e301f606cc9968e8f1d2a0ba43258035036e16d42a785510aa61514ad095a3042e10fc72f831b1e0a1d54756866d0f3a1fec03e8361052634120d9c0fb000e192c7918e951d52173c13f84e51c1103ee00382e3053e03ec187807d07e6149c0db8c290366470c12d95a3042e38dc7648ed31d66389c7328039079a038c0508b0d0e250c3e2da85a509ca0622148c7550cd903ee2df80350a9e1514222844101f6139483281d104ea38720e8c7632a6103ee00382e90aa645442a2854f088211142df829f006a06dc3488e11138a173c047830f0ec61c8c21795351839001e07d800707e6139403e8eb104b63b8a07dc3f3008e00d42d9854f0b4a1514a158445087e4cb41148841153a06a419d88272935001e1f984e5006a104c34d86111c6a3a745688039125224bc4c288b51c6a01f402385cf279a470c71281e901f603e400380e31d1e0b6c74888af2b46085c7528e5f0cae0a440e8469b8d362b64475469b87e61394348c25b00f9139601a964c867715442a28c4e816738444168e20806b16d42d28035031200d405984f309ca06dc287804709160cecad186411c9a56d410c822b0b9e029c1ff81e514520f7c74c82751dd50f7e4e78ed91d2a271476f873b164d0cee059848b008e13cc0db85110a9e151422283df0b9e029c19d802687bf08a4160c3c9058100d62d885a5006a060424e433b9b6a3ba201ac2e105ce0bac05981b70a1e153c2a28647091629cc01a84450d3e13bc36282dd83d601f201ac55105d60b9c53991bf0166122c08182e1009613c42798461082606dc28882dd19ca02249968027013a07ac03e9483105208f419d8e9d1d623a447478ea50c6a00d43bb87e907be26ac3cb433b84e63b247718635114d08f62a88553063638847078e0d1c060cec70d41eb83d6384412d8e0883d7099c12e8e948167153c2a284412b4610fa047c3c919de1a6c04788752a61023e1e3869b19de1b1455f86f510e21a4431d86431996549469794cb2b5234540bd8ca9034e217c0d581a1037620ec1e180b304aa497407381eb048a2a54047939083d7549465481ab034251140f54211999e09ba059c63b0bba003c05680b322d6098c2de854f047a07ac99d9445042108f631d823d27aa33647b796e6957f21d434dc3c719de1a4437b81ab034e068443d88690d3625fa108c211157d1a6e36286f90c8e32a43218e5d0c7654943f486f71b0e2acc34d81eb8e0a07ac10847059832340463f8c830e0a333268ad6a10bba25640c485b5204d33be68a8d17079209cc67783c320d9345e1e4869107862b32677c3c90d2233bc133825d1eb919d601a87670ec21d4c68b8d1904e6327484386752115346601a907120e619d483b4d17806a099c12e8c9d218219d485e4d1587921a44677c3c319b528d63f48761146933a6739825d04e6420a1a8c3512a752a8655094ba99cf39cc12d8f7e946b3e0c51a8fa499b72b341a88f8c999f38241368dfe99973974a9287e9078e32a66548cef04f209cc8124ca99f123e6c1368f66994f42ec13c902a8ceb11a433a4c9da10a4a6485d4c99990a3b447679190991f0d3c33e4c1f8cee307c12d90c521921fa48554c879d163abc12d8ee0904f00f40d38a9c8d230f1c34845578aa2155c64b469187921a4437b882725c6217c2ee8d2f299606ac0be818126fe0fe471f8c990c8e011c31293d7017e4f343618c8f18223dbc64290032212441c68c90fc8d2338fc43f876710f61d4c43a88690792209c1e181a102fa32640238d95279a1b0c87684c3190e1a449704c8789823f5c7e6825b1fcd209e41e8826990b293c8c88ea304b63a0a527c07d04b6) (ReplayFast.packedGroup 6 0x52644fb41cd833e279a0d9ca2f039a28bc0e88a3d036621bc52141b383aa28dc51781b3141e06a44f381fb822a17c20f5c3cf07a21c1c9ab84a883cb032c4fb41d583a228f443c8a2e83a328bc0e88a3700c6068c50d80c513d907460f587c313fe074452581e513ce06cc50781d5148628bc0d189ed2d3e4af450341eb945e07340d98a0f03aa290c0f289e706660f3454787e70aee28bc4ef8505079e179408a80c50bfa150ca688a1b113619e40808a1683cb06a451741d5945e074442e8a4a83a7216c51b41d1945e07440d489e683a328bc0d98a0f003628dc0da81cd834627b20dac2af13a106ce0d58a2e806b23ac1e480350ed20af207dc3c9057902ce1e48b86806b00d417085b50b4a0624285807f230a00d41718ad90b66169442080b303a216c42a885452856200c134807d23b207941b888572c9a12541e483e0816700d4285807f230a0b8417189a6806b00d475b85a5039a16d476c81b300fa06248be8e6b03a6074476182f9036a142c03f91851dee0f3417584330c6a1ddc059835f058e23f444988e3113203ec35a91bd1c59074e28786590cae3c24780864107fd03ee735805900fe15442a281d503a60a5c0f48c031e121c343578f0081671ddc17c95152b9a3c247168659052e016448786b504a100d60e6803522fa06cc03e4035806a099c2a8855303a20c6c2d885a50a1601fc8c281cd093a16d42d981eb03f608f417582f9108202cc13f8ec91bea11b469c8d3f0842119c45c40b38a1601fc8c28e17016634fc1ed8d3c806b099c2a8855303a20c6c2d885a50a1601fc8c281cd093a16cc2a2822905d62104ad1823d0e1a00d4219827f105a03ea133c1cd07e508f6707827f1d7107ee759827f1c1907ae732827f1c0507360f58047036e16d42d985110a9e154c1c38383039a45f4053860d004e3c8c010806e83d706040f2807d28560744285807f230a07ec4e7823d1dee3b0c71e8eb71e0237f4210813b03d60d8461e423d84d207aa0fdd69105e1079602381b722fa029c77895cd0c1a3c8c0f241eba8560744285807f230a15442a98eb915b23b247598ed30c96207cb4885a9224637d44e2831b1cca108417c8c2a83a3089c1e282b6839b16d42d9947b070d01fe03f81cd044e07420e6c00700fe07ec8ba822d045e085439681cd03d507ee173807f800e01fc8ba41d1a2ea001a03fc0070a164f9c2a78545061e01fc1158229088e13cc15e41b384ce3b641358e1080ff0744003804f0a164f9c0db85b10a22169411e81b100fe090c21a80890936029c013407f800e06c411e830f03a201fc414804f0a164f9c32681b70b6a143c2a8954303661a9c35283ff03f6225c45f971307be029c1c7839103ca220c5148aa91abd08f60e881cd800e01fc414854f0aa206c40e69483047a1e72187c1d100fe20a4285800727ce06dc287854f0aa20f240d883af039a0c3a1d7c007075e0f240d884450aa6113c03f804f0a164f9c32681b70a1e14442a281eb0912029c0138cf9011206cc35283ff117e0f7c4168ea91c7a37f463a813b164d0ebe1e483ae8867388413f8f0a875f154400381d100fe20a4027850b27ce06dc2d8850f0a22153c2d281b103f6090c21a8089004e029c24d830fa906298c11ec7530cd907ee00384450aa2154c0e882e106360bac03f86a5039a22fc69981fb0db620b49e88b8a83f70c3c75441d180fe142c00393e70a9e15141098219042e1cb4223848703d6074417580b31c3901fe03f81fb0367001c285954305d2193428782eb22ea073417186a5045606c41ff83df047a06cc754423d84ea0c3a0fdc07f000e013c28593e7036e0bac277407f800e01fc0fd822f22e907ee003804f00fe142c9f381b722ea0b9c272407f83f601fc29341eb83a208f4832407f83f6142c00385b50b4a0b846d1807e839b153c2858545000e34d48ba81b10d2a1e7203fc1fb00fe0b3400388972b6e001c44b942b0b9d01fe0fd82e10aa6001c28585bf2a86454421985110a1e0b649f3864d082606dc2d9855122ea07a48df82190d4a1a7c34a822b0d6a1764222807f03621e741b883ff28260f7c63a81cd075e36a20e6caef110106c6285807d0b9e0fe40f5407f8a1638d47588e5f1be222bc0d88055005a01fc6388c3714ce318c44e87930f16259c0e68c24888b111474845bf83f6149e1708007009e142c9f381b709df13948ba44459d72142c13a844507f23b0a272c5b50a2216942a2818914be12241f3ccf9004d0ceeb168bb483f707ec14f8007009e142c9f381b70a2215442a291750676173c0e8830f04ea3ae47598e110912029c76780270e8e04c467c86a504322e2c17c8e648677001c17880ed0aa245d40fd829f009e142c9f383d90a22153c2a9854507f2121c0f5807d0f3a1a542238cf9042e065c18d866d228a0f9c222875306760be475982731c19111675c82731c1d0f9e70182731cc90cee5c582af0fce2e145bf81ab1f8e2e22187c00722ea0a7c027850b27ce19340db850f0a2215442a28ec31d6e173c0e88e1d0912029c013813119f21a9410c83ff1cd631d448541fb800e16cc285854f0aa2154c2d28545061e45d48df833b1a6a119c10988411d863adc499831b03f639aa19dc007061e45d40f484130a163ac47488e8f1d521ddc1fc81eb00fa1e7432886951d4a1fa4315868711e6)))) (q (q (ReplayFast.packedGroup 6 0x1af405b8b1f07b2112c98841bf825a2cac58c8b15031e0a840d18b250ade50220c7cb15031e0a84151826b1635063e0c781bf07922c6a0dfc3ad035a0eb42c6418f962217ac58a812d165607ac58c8249071e063c48888ed037e2c6c4ab90b720d63a5459285d114b906fe0df826b90d22c9a0dfc12d16562c641c78b1504921b6c1418281016e06fc55d41eb962207ac58d8865165221aca6f41eb962204b45958391216e0e7458b811d03d604b4595839110c621845928453164d07ae1d68b11025a2cac59481ad010e17c49748063164d04b60038b2d025a21740d681e5800e2cb442d812d057a2c6c59382af0bba20542f5816903ca0e2c58c929d073e3a64b4341e5825a2c6c0b48007165a216c15e8b15164e0abc2ee88150bd63a54b43906b253a092458c412dac82001e0968b11000e2c6c0f2808710e22ca20f2c00729b62c6a003c12d162207945948087025a2c94974801b000e09ac59341e5875a04b443781ac825b2c540968b1903d62c040d08b1b047a17b415081e51bd25154593854f1d321d7c3b984bf1dde1c5459041eb825a2c640d08b1b047a0e6c58b8b15054207940f58b2710da2ca2096c23d025a0a6e0d08b1a825b0e2c14d87e70b821594096429b853614a4594429b87162f8c58a41ebada235aa0f2c1eb162e59440f2426b964a450c5908b25047a1c1c588886f1652486c4ed91ed082a12c2003c23d1622210c592801b00b6179c1d6845509ce0abc5628b1915c6153c9a1915d04d64e3415e8b1d04b206c4003426b964a139c2f38455047a2c44421801b00b60abc5628b1915c6153c9a1816f103633cc2e883ad08263be48ec959e83d707ac11ec1a3164907ae39a81cd16562c54a9a870903ca23bc90e953d16320e6c92c829b160107964b781cd16561cd41d688432242074e3e687e683a3017401341cd839a07441c881d30b8a0794a25920d0a621e1c94587e724422e0c0c68b7c83cb2ccca6e899b0aca52445a241d383a60d342c489cd024e040c29493e50fce0e44523924283ab16241a687d50606049c9f282cd19ee4f0410b95a083a7266c4e685c5168a512c5d089c7031a1e1c4a58bd083a323e40e6c1cd033e2c5ca6e899b0aca524459441cd839a067c4cd8b28839b2d643f182f70b8a201c057819f1632278c1c6878f0a52482c4e68d590fce1e343ca89c10aca4484940896f0f92487442386b712c6241c155833883672f0c2688bdc825b509c3cc40af8366073452580af025a0f340e88a3d0a521f9c2e0856522424cbca25897113fe281c34493db138d074605780870365073605781b3039a021c51e41cd836602bc1e683d1039a281c42c8a430b8a06344308a1b146e25e436c84db1285073605781b30a0a0f4411e81650bbe17146ab880d12de24d49e988c92a1504b60e68a4b025a290c0e8885f141d0746057818b11f206ca096c12d13fe073452581b3015e279c2b8818b0bde177c28283cf27a625bc52c8a3d10ca06b2096c1cd1496279c05781b303a6281c9208b0501ba4e9c0968a4310b607420e9c1cd257a292a0e6c9e7039a27da0e8ca1709ba28da0e6c1cd143e02bc0d98571113e50143fa8e43146e28f44ed88470dfa074cb8c896f27a607420e9ca3d146e06cc1e683d1018247a46988a171436135c2e18c6f12e224fc23786df03a321b452141cd815e07940d980af135e285cb8c812d815e04540d9857113be22f44b78c6f224217e450d952b0fcd02be4f681cd025a290c0e88a4b100e06cc0578a1f07de25bc90e954f13ed07464f681cd025a290c0e88a0f015e287c4f681b3079e0f441f7896f128e074c51b84d5095212ac37e80c11afa298450392d313fd074e0e88a0f025a290c0d983ef12e24814344896f128e17140578a1f13da0f341e783d103a6030498c84ab2a9a286c2648a170bb607543c38d5d24661f9c50391dd07ca0e7ca7d41d583660f34430924f147a4d843f341d383a2283c0968a4303660fbc4b789ed03a6281c9698a9913fd074e0d985df0a0a0f3c4309259147a29644ff412d815e287c0d983cf07a204b451b84d503a6279c2b885f912de251c254870b13ed04b642d80af143e06cc52581d5147a04b4503881303d621b451b41eb89aa07aa096c1d5147a27b409687ab0fcd04b60d989ed03aa28f452580af143e44844b7921d16b221b44ff812d146d07560e88a0f0366074c4f38a4b13da0754503826b0fce4484760944d13fd09ae0ea8475140d07560e989e703a2283c199939d1495074e0cf89ec83a306844f640af93da074451e826b149607540e681b313ee15bc19980af140e0bec521831b13fe1f0c18782a903a50c6e40a81b302d227dc2f6885b074204bc9de8a37250a0aa425e83b904c62892057c1b302d2177c1e68505079e208418d8a4307de4d844b787e714b2142c2eb8cf3015e27fa18dc85b146e0ebc3e1831a875f06cc4fb82a9061e0c6e18f89fe861f0ccc2b7801c84d727dc0e88a3d13da068450781cd0366099e19996d112a907464f681d103ab068450741d193da07440ea823d90b2290a0eac1b3033e279c2b889f727a625ec49281d513fe218451b91cd16b2281a0eac1b30ae24f4c4bd89252a96218451b41d193da292c0e88a43039a06cc4fb81d513fe5134503852910da1f9c51b92af224107560d982a107a9074652581b30722) (q (ReplayFast.packedGroup 6 0x4b459b8bb7100e49949b6859901820fac70f915d174e0fec2ba8a6487d72cdc5db92650b3a164c9d189c312a224f445e91bb172606a409681150ba2201c5d486d9105e1e1c9e787e70ad60fac23b87110a310fae3f3856b07b214546618ebb027d07061f58bb717621c1c2508bb5100e2ebc58585c50bee0704a9b896f094a251c90e94f687d72edc5da880703462cdc23c8b6881ab06a41f44077976e01dc43681a3176a2ebc403912112de48745ac966317260fac5b488472a9e1bf406a8baa87d701dc4368bb503462ebc890897116b22e4c902816902160d14b1e8ba8868b176c95b40d583462ebc50680d523d234c45d386d5175101de5d881a3033e150c5ac8b9280eb01d45c98077176a17245db83e9025a2cdca258baf10f22ec4920833791a2277493b407580ea0fa41a182cd05e22acc0258b6901da2d6459b80770aaa1f545db812d022a2ed42e4856b100e0fa423c8bab066e498c09f8c2d117a2ebc621887917610cde2c293291c3e01fc60288871f8a4a1a04ec52907d101de1f48345292101d61f480750a0a2ed203ac3e906861f548df807509522e4a03ac3e906861f5450682cd1a4a04c434c8a0d1a4a0fa41a18ab300961f54166813114222edc5ac8b3701da07148df8ba70a0e07a417b87e3025a282c057809d00ea2ebc2c18a8310e60934acf40758b92201c914841707d630b40b0833700ee01d448244a9974e144c1f483430aaa04b45db835f09520bd4178918505860e3c7028b3703462da45d782490daa501c5d495b7275112a6b31810b176e0fa40968b6909522cdc9d39241175e234443c89dd22be2ec2254c0ed09d22ea49fb84a889d32da45db8807025a15ac50685db03462ebc1f6854303022eac5d88f0d01aa13a43a989008a0f04b42b583e9176e150408a8b370a0a2ed494084a983462eba15dcbb708f20aea1f4c50707d20d143f343e98a0e074c2158baf17662edc2548ba907d2170c5bf847513262e4a254cbb30a0e074c2548169141a173c2f6842b176e1f045d785d909e62e9c2d485bf1755173e28381d3085616dc2e745d9941a17b40b485a917561bb45db91db174e16fe9d58b688b53142c27484552a8a551c50c45078a0e2ecc25488828a0f2ed45d98bb70346266c5d741d3976615fc1a281d287d32ecc2bf8bb317522edc50684a9085617b40978baf068a170c3f3850b0a0e2eac1f48c270f122e4c2d2c39b1bd1141e5d78ba90b8654344b7921d068a1f9c28585ed094216941cd85068b4b16a45db4473976213942d28bb70b7e2dfc3e1812d065a045c40a85dd175e173c3f385c111ea2e9c2ec8f8f016e4484462897112e601c449f896d24d64bb48938adb0cde1e1c28a88410da658d4264848b08e62ea22eccbaf102a173c3f3812d065a045c2bb80ed291d16fe27285a5176e20545d78a0d0b7e4af440b8b930b9e1f9c31980ed132a1e1c2ec861504a218d2319d2bd1726297c5b4824f0c6518d65b4863384921a822e7c5dd188916fe5d787e3176216945db941f09ca20542ee81ad02d20e846e6812f1aa24a1425c8ee68b4b1f8c99544a9825a2cdc5db87e3085650145d74345976e14145d987c1025a15ac2f18503068a2cdc0d684a9022a10ac5d48bb116d252248b6859f13ae276c45b88bb23da2eac1fd96b303250d162828bb3025a15ac2ee8bb70bc6140c0d18baf0b8244844b7897312da49ac2d285bf16fe4bd4a0192ed22c22b6c9bc8b930f0e19bc5d380ed00e244f41a2963512b116fe2828bb303462ebc890896f243a2edca2685a9a7122e4a2d2c505276d16365d9857f833e06a459b8087175d158e5db8baf2896067c59b450590de14145c9886d176221642a1cbaf0b8204b42b58bb70bea495c4b7450590de1412293cc4316d11416096856b175e06b42e08859176e17d44b7921d10da2ec4a26914d16fd13be5da857f175d13963f1888a897b2d4c26b8b5a896333a467344af8ba2499a255cfef1fd214547dd44a9966e483c5d9449b8bba2102237ca6f079e09a413d902286072c041818dc8850f06148c891b9050d10ae0d180630bde10aa236d385162609ec1308f30885704b45f5801b085511ae3b987690ac503d62ed80f488cf439c86f94311ffd1116b50918c85370d6414d443397660e445fd427d84fa11ac9a09040882b418c8448feb297a442a1ffc18508f90f461e88d8a87e72f7c5ec8bdd01862cf21e8c3d11e8a1da43b78c5b22010f4675f8f4d28ce3c4a1e7d39b14dd0ebe7ba8fa926923e9a18dcc5d063609fc13d8f6a86374dbc81c43039042221214dc10305e90a0e316862b0c52446a140c0912d9d09e67aa8f5704b63d4a137c12d065e0c945a6426b9e6a3e2c85f90bd1faa2f9c85c423da8ba04b2108c12d022a045c59941eb842209bc13982791c8906fe4a484ae831f1e1c3c886b8825b06fc58d812d1656063c59681cd164a006c5939535162a1c241c882bd0db643043d790be837f536c0df8b29034253520dfc12d165617140c78b2d03422c44b29818f165a04b45958807162a0684588887b164e1c24151922f13b2268472d818d2a1d063e0c7829b025a2cac0df85290fce17244318861164a54d42b283910f3106fe0c7829b1652063c2f58169037e208418f8b17047a04b459585c50f6253ac3c3879112e225ec3f3893f124a595c4f28a931e6e) (ReplayFast.packedGroup 6 0x2c8c34b89a505e60bd4053870d20510a1614286a30de60d4c15b470d860a2642379c6a32b6a16fc59146979646029c06842858d460a14ada8e14850b21ec142876f18710a1634b86a3038e012c14286f322ea0b3a379c6a3056d114e1c884528d733234aa8872e83a300f405181d08d5f152ca0646ab8d8a1bca353c9bf158e09fc1348f808d4308b4ad0462386ee2f82068c5a31baa24aa067c2ad0c450016067800501a11a7eaff87451d4a1cdc756469b90fe2bba34ad0c304ee3eaa348cf6522e51a3613a827f1e210e56ae6839513011a1e6fe82751be919ce78082751da518d677b82751d9118ce3b684fe8c432c8c1ba95b32b6a192c2ab45d3a17e442c39f910e8aaf1d5c2ab8fbd0ed62ac22abccdf04ea096c851450f90fe21dc37944ab87921dec1e483f909270f0c1a842d98bb65302168d3e7059f2a6c3f341dd8ba605f42e985cf011e0b8c17091c305b228242e7808f0ba63a048e182d9059e0b440238647002e0f0c0d581dd0dce188216cc5cf0ba6023c248849323863a0417082e308c2191c1e181ab034e12ac2ab850f0c2a186c37386bf0d8243b442b93b105b222045538019237e36342ca450f8ba6173c32384ab07860f248cf850f192e4ec471f8b008a1f023c05d850e8b2b3bcc75e8e3b1dca37dc260c13b286112ae2e7808f0ba60f0c05d80472386191c0de83c90ec21d4c37284c10956143e2d682531b923312260c6e50aa214442878595004e076c53144ab8b9e0b8404785d309260b8c9bf887b0dca1d4c43a876110d2068405d848b0922120c74081bd0c664d1c11d8d8522ce1f9c0d083c3079212ac60f84c08c0b01f456c825b0c2112ae302863504b612aa31acfdf1fb214547dc46059f9e3f4c28a8fb68ba703a441f85cf05c2174c30281888ba70f0c1e4835186a22b3218ac04f27c219cc8c280890d4e0c521a8c35119b503a62e785d322ea013c047848708fe123417082db05c6191c0de83c914be06ac93381a10312268c1e1959701d2381c31082d91aca21ec3a9916721d209e431a8acc84f3291413c8a35098118d6139953a8c430b440ee94d30dca1f543ee88808ba7173c170808f0792174c2ed8a5f24ce565c55087e68ba7174c51046198e861d2485f407980f231fc0438b2e8b9f173c18bc1a1062d173e31085cf0d8a023c2ed83c91c7e1862319c25706fa46e2310c37d1de91866ad481eb02f118162dd85af0b6a16ac1bd90268bef20848ad45d99872177456045cf87922c8c61c85bf814e37542d184a48b53095439894c681b351543d280d88b2b153c2878aea8aff0d3430c457584660ada2b1c05523ae521a0cec1b70fa20e7c0ba8add160e4a740ce82e30d961534541452589e615ec29283e50d1a31ca2a1c6790ae624ea296c7612905149e3b782bc80db01b42b0450789fe5544280450580aa1812277c2190d5513a63b787ff25a909c614f82711646168c61c84a9814e12960c2894c88ef029c8b9915b268d0e0e0be83831b1d09c61388dbc88e317acb4340c9815a028c06443eb86b24f94ad182f487d303145b64363855e01da19bc1b703762c8a15dc2172b2107066538f9082bf03544148baf16fe07045d4815f176613bca75897112e624fc4b6926b05761f9c2eb857f025a3e3c89392ed26f234dc05b882d1aa615ec5d342bb96fe51a42bf812c8383176c41480770576067c0e08b9310c20e7c5d984ef08063e3a15dcbaf00ee2cdc04394b283830e3c06a415f90c201da06acbaf01aa2ecc29487e70aca01dc5bf93d312de03740af8861033e2ec459b893121a1057e5d780d5176614a43f3856527a625d44d0897324d625c4902868900ee1f442e28b7f025a045c0af80ed1ace050428c813f0f0e0c8411e83d900e22d448d18861174e18845d884210db620d43a58e430dfa2cdc92a94751725057e5d780d5176614a43f3856527a625c4902807702be20c436d88611761057e5d985290fce01dc3e8878702be21841ab91bf05ea46145b482bd0c2e3fea0afcbb30a521f9c3c6878702be2e4c5bf812d022e15949e9897324d625c403b8b51047a4c040a0836310c22ec415f90d1105607042ed9267187e3fec1fc90be8383481449f8ba9283e4d920afc5290fce01dc406886121a22ec206acbaf0b8a20a42ef8b7f09de15bc06a8b9329d624dc4b7897112e61e1c3c8893f12da49ac3f385d7251614b48bb8f8f025a0f645d380b725da4de48b084230b2a3b342388489175103560b7807710422ebc5bf85eb29d625cc4b6857f025a06b48939469073e1e1c3f393cf0a16175c4f2854b0a9a354492a407780ee1f9c2948bb30afe0fa203bc075175e15942e08bb700ee2dfc9978b37033e01d45d78565176e01dc5bf83e90a0a53745da407780ea03541f480770359035603a8baf0b8203542b18b9281ab040c0ea858c80eb035403a886f176901d606a81c110f22ec42c1807516fe068c1f5407585761f9c06a88791762057c5d486d90b962edc40381a3166e06a403a8787105e149c4e142bb8a5203520e0cbab29222edc0e08bb5100e0aec5b441c1835214120afc06317622edc0d4812d07d221bc5da81a302be2cdc19b930c82bf018c06a81a3166e2ec40d4812d022a17445db815f01820cdc0c9415f82ca2e4c0af85831052018c0e08bab141a4f2c8ae855d0a9e317c53543eb8352))) (q (ReplayFast.packedGroup 6 0x8d410d910b18d2418a021d03f187227840f8804284670f2415b41f1816630e2021c1bb1fd63e9c04f86fd220a128c24c8f4b077e442c59f83812202010c0f890e3040e1044831821d197e2d5a0f8c0431db23b74119814d197e2d5c0f890631b6210dc6ef43bf89323d2c7f58fa7220a128c019809f077e418c02c8411052e07b406690e31156229421c910108d202e221cc43909d112667f5910509463e9c04f86fd0976442c24c863f097a104c3b7927920c607bc20844999f4e441488084991d7e11a48a08bc8897b441476c8edd0c7e12f40f481ef20c61dbc35644bd9fd6128c37e8ed91dba1044831821f283a1ab225dc62f0ca61cf41048423266512de02c8297096d104602c82970975100e8ba910087e7297487c43e7a21617cc8808489060a45d202ac1f500aa0a3446f43d183ea35b21bbd47b211108061078201221656d481f431ba30e4f9c35791aa860b01c488581e90392195c2f9884b04864404473918712d6104c17486850c564442181c1f5041e418c9bd910a8547010415d82170c16071a142c249054641ac4bf90be84db1a54888424d873e154c2a88add2725070608b82a925ba48f20a4c08f06fe1b14b6180e901da1b4c1e382ef0c8e520c5398a510a1e335443d8181034246340d3824b100a0f643f38c6102922e3c0e0818d22422aac6268c0e838332c46f08c6b154637920a4ceab0b9214644a88689243a25c42fa8de324e6353a074c64305d6060421494bb2b5207ac362883d26e61be40a481c1049a0b9411080e906ee21ec6e8888f231903a60c0883d0292093407483c3256509361758181156d092e3b38221092d0706175818129761b1441e93730ece190c37c81eb2b52148c2908afb02f105260c082eb29761b1441e93730ec254943b386430df21184031873503d656a421487870bb60944a2a894d040a2dc416c8a4d002e29b40268523110a104c20393270fee052444287e301da06b4a8d8b5903d217fc4c7894f18fa07043f3899509c507060e0826d04e63db20f0cded04b22af201ac0350dce023c36286e30bba05f4700919103c20af412c41e18a9e1afc391807f09f500d637386c30d7e1b1437186c10c2a177412585e703c20604126817d154e01fc01a916f1931093612685dd0d821afc361824b03c221bc2f386e7011e1b1437193a107f245bc2c0817d050e311c2a782590aea1102126c5dd02fa1b0c36286c10a1a492c734919084971b0c35f824b28161b9c04786c50d8217742aa938107f205f4143871b0a9e01fc12c843f088208dc3b2424b8dce023c36186e30d82155497f936904961b9c371808f0aaa4bfc2ee817d0d8a464401a8c848497092c37386e30d821b0c306808f0d8a155497f85dd02fa325c286826100f9092e37386e30d821b0c047855525fe4da20f0c4c3097e05f47494187897a2d520b9c78707b2060454994672009000632b80010d09036606c828502e6093418282b70ede1dcc02280bb017a176c0c381bb28f656dca2a91570c1a331c0b794c10e3622142f584030c463cdc28883e707ed061e0c38af9060a00840f04187860a1dcc5cd876f0de21d7c2378045050a0adc12681730182128c6988bdd16de2eac14a829704962e641c5908d209e1fa410d907a808b0c143b9875f053e093406c828502e6004c4d280450b424f342378b9b15f2365c25181870497331c1818885073e0fca0c3cbdd17322f645e48bab071615bca51404581b20a1418282b703d21dcc3b7875f0e6a00a40248045007a110c17a81872b6e11bc3788b9b08da108c14186530d0a262446a81e117361bc421182b7043607a4979802115962daa0c3c285060a0adc06c804505ea086c179803d009200a40078cd70ee61dbc3af824d02e61cd41af8cc7110a17ac189839f01ae092c60a81868497110c23786f1173611b4211828315f2092c73f8a5320a10c4e0c28402860b03640c28173050a036412685d906262c8c2d18dd5110a100c0c3c16f014e17dc1b89687030e0bca126c285035205cc433842a81eb029c4a640d9850a05cc00f8867035210aa00fc31b01b227841428173003e093c1b882ef198e093200fc0d9050a27840b9801f01ea3bd4081849b110a0e840d640f5803e278405680d9050a0dc492c935b05dd007e00f89e1060a03d41288cc713c2094414282ef01b205cc126c885160e4d6a07ac9e1003e0c1417782850c1a1b34365824d074a216c4f080b11872515463c8f370ee603d4007919718720adc11a84110436278405689d3003e003c0f481bb0e6a1dcc2358d9719820ebc98e827d22010c161b88be904a103664f082f305ea03641b88305049e094400f8be881b305cc14289e1187231e410281890bba2214b5094551e6e4ea4b508d430ab6157c17a8575056e08d4a2a877308d61e9435787e709960d540d69285237a0364306800d232e0f441c88bc517a6135c5f84285850a0f2461c44f792561682142c7c7050a16fa14dd16708aa036a142c3c51c2905ce379829b02e62c8c14291d90ee90a6e0b9870d1c2905ce43c8172840b16ac2da816f13e505ce61c887b056e1dbc430886d13c20d5c14d82ef05ea3bec102810b02e60dc46a3824f09ee090400b9329012905ce63c89e102f606b40c181732d0e046c7f246f389921bcc2358c388de71dcc379470d86a60d5c15b46f38302) (q (ReplayFast.packedGroup 6 0x3d2c05990bf006e00bc37e803f045e085488585d320c617cc14683c12202238447288a5116622841f383051f4e1184173802b0eb602e480384130012461428980f8807f1324b07803715722d4419084c916b600fc0968571244a17e201fc03715722d4419080011e9602cc85f8ed91dba04d40a5815102b2067c8038b2f005a021ca9f805516be2d8c83187d1069a4bda000c0b3217e00dc01786fd0002568c88585d30ca600fc7f581a719ca418c81a88e111ce23a44b583c70786438c0348637048e35eca529110807f02cc37e802f0002017401f8375034236ba01fc041036e074437f803f2e2646ba01fc1a72775000601781b7016600fc1ba804d03a2010400093bb033e3342029c311110d000605986fd005e016411885d32216014c831804d217e00fc844828906ea00dc2098435000101660299063009a017405990bf007e42241448375005e010401b86fd2426398c20984352216174c000d1010c5a000423086fe80a700bc0db80b3007e0dd402681d100823b6476e821719ca377c2c38092809b02cc01f8375005e010485f80371db23b740269063042e33946ef93e300c204d420984352216438c880862d2ae2263448482a30c420bdc19c404d9fd642fc84482890d7600dc01786fd1dae3b6c0e48659206a016447088e311ce2d2cad188f711d225ac48c822d2216174c6bd912f21c61c641af84a70c6e210c88882eb05c6401c86c90db05f2038c1d482c90316180c3bc804d22e210542b98052812704846d8403f848e00bc05990bf0dfa568c88585d3007e08b410b90e320c601a47f58093222218dc4c3898507c6025e87c90d906e25732049c02f0082091cad1910b045a438c10b906300d23fac02e819705d60b8c0b88dae80d30a343298037005e3b5c76d871300b2238447188e711ee25ac48c863722220bac80382e321b20be407182c50592180c3038779197a55c436487190fd60ff4545804d00a722444ed9388809b04e408f403f816600bc02090bf006e071c306803f00873fac1478b4a807f01740cb8d4502ee094201dc229046500de01b81e9217e00fc01d82011e9500ee017803f008e42fc01d8feb03d206dc37e804319ca026483181f7221610f48828cbf15bd010e02190e302b607a4017803f008e053485f8ed91dba013488581f71b62418a026c1e9005e56d401f4043a17e07a4106820b03e6442c0268f4a807f42fc0f4803f1e96010c871820d03e6442c026d58720c5010e01782e903d20b9c8ba8a9b159d00fe85f837503d200bc37e820b041e07d4871910b20c61904330822321960b9c0e3917505560ba453e800d153656543f3833d095a0d0404e403b83d200ec7a5803f060642fa01fc03b1e9607a401f91c720c607e487183c5057100fe01d8f4b005e442c56481fd20c637ac87c403b805e00ec0f480411a8a067cb49403b805e00dc0f480411a8a017404b85871db23b7485f8375032e04846d8906303ee568c885403783d208ca019d34706fa11da017c043005e032461c8b231db23b74252402f816600bc7a58033006e0f242ba4037808600bc7a58c39164600f40648ed91dba13da019c043207e438c01981ff040e07b485f910b238e418a019c033005e3d2c3388042806740fc0199007006e30cc021802f1e96441437e89e1007a0744070805322162cfc317865325e6236446e82f5116a25ac3428413083a4eec88081350c920fdc28980f68067438c0178f4b0076442c02688d300a600bc7a5803f0086017437e8225032e418c07080e721b20be403490bf039e238401988f72b2501a602e803f032e08dc07e8092809b00ec885802f1e9600fc021805d130a014c112819720c600fc8718043009a0b9486c80fd07c6351411b90be80a72c8c1e48237056d013602e92e328fa014a01dc043005e3d2c882903f0dfa19bc31786530e7a00cc46e896b0d061a14558804d222100ce01f903f035e00cc01d8fa72202028c05f85db02fe040c240871f28164a7a029c19703a22782026c413083a0134880402f84e242fc02186fd1db23b74029802f015a5734a2a916702ea54cc06690e3046a01a415b40cd819a04b409d8183200d03360d28526805f40fc02191c720c607bc017908913c201ec05090e3046a08ca03dc2930a0a5562029d03f005e441437e910b167e18bc329820908464d4a002d0bf220a1d047f580a7000a0284871805320c6452c35a825280a742fc88287411fd6128c37e8ed91dba014c26284c3081a169c2db85b914ba0e0c8da83072202289c21d910a80a72f6c6648b56800b44142518053051e1bf403d889d115200140c58adf28aa43a2050c13b0302401a021c04304e242fa021c6fd01423d2c1e480431fd60adc06681e9043a08dc8828b3f20c6452c35a86bb06ed03360508f4b00863fac81f8dfb056e442c0f4821d0c5e418c0f88cd721e203320f8c1e91fd6418c021903f091203367339100814301c41e48f4b1fd6010c76c8edd03e20adc25481e9207e00bc7f580530086422410d84610142128425191050ee6122427f9101082618e49d740a1852a02840f4903f005e014c066421b9fd6422414a80a103d240fc01780530436033625b80cd20c622b410f88d725e6442a10dc4a109462eb43b9910483e30adc0d4812d0ba23b6476e81f1052a0fcc84441f18302583c803813b21c6) (ReplayFast.packedGroup 6 0x8742708af9094601d468d8d0d1a120ccc1408c2080eb0a5414b905080771bb44f080d90f7202f4591873508264fe43af876f292a11bc3788423083a11b401d807500f74264130904680eb09ec134901a80db52ec12c951080d70784a5d40698dda1dcc5914061881e1584035866c806f06ac0d48867006d016659a9261166501564f7881d1109014e42a8043216e476400082771f3d013613b800080872154557403386660bea009c013006621a415b4033806630e200fc5eb269e215a009c01f002600ce59180a70bd603646ea94552b6e094c8ab88610c1a186c1028ae31e6e1ef2009c01f01b2010c06c82b50026007c0f488670bd6210c39a800104ca1d7c42d886129361dbc1e78b9b0de21adc31486530066118401d846d0846312c99b898712d21c5c2518af901b64e5c0b485db26ba14dc841908110a246d201dc0010d6e07a410e929f15f2452c9ae40338ca6000435b81e92ab62be4251914b0e2e26644c593370826108c20e923b08da08748304013803e219c39280331aee22c401d82b501b2004c4d2923b10b62184a4d876f1b2e00f4000910314a5010e2f580a728f651548ab82050c1a186c79b886110b61ef201dc0330e4a007c59180a70076010c02694130ab65154b4a404d90ce007c019803b1646214c053804310d21c946be85eb009a1314b4a876d0b62288c122404d8e4a029c02192a11afa17ac2a4855d0a9e01b411f876d0df5010e392825522e6487c261855b081a16a43b6823f048a0c24b4e403b964622c47d04033803e028c39284a103d2210c39a8001006657341e78b230d6e1dcc3b78b9b0de2194c38b899913164cdc209842308da00f4b46805d033e0252019c0a30e4a2084019961f017e05bc1ee40338bd64a74583824d28aa00ca00fcc3913c251543af8773003e130c25f95cd015a50b48b3401f90ce218442d801f13c251542f5803b01b657348de817510423cdc618403b90ce218442d801f13c251540f485eb0076094477a824f186202c479b403b93a630e4433846b10c2216c3b9875f003e2784a2a85eb0e6a00044108fdd040a3cdc6188dd104a6005c0f383af1a5a09f2000c0030002219c016c003005a0eb40d48001006f21e4215402d80021cd4001802d0d3601d2000c03b000600dc000885d10ee074a000d0f90076000c000910f008321540d58882806f43e401d8001221e0eb401b8829192500de001803b006e2fd45bb8bfb10ba2ff40d18e88806f000c1d681a9025a43e401d85d10bde00048878ed9066600b402d872f110600dc1d4816f227a206c02095510f0e0314b6c8bd480832d2459887c1231100fe0d18b46807743e401b80030356218c1d48001221e3b6476e80030ba205bc36381ab10c617bc02d872b0cba442cb0782bd0c3100de0d1800280572ddc5b980871661000e55c8002805304b400481cd033e2d1a004c19f1691000e0048003217e3b6476e8029033e04b40158b6916e60abc2b88b75005a2dec7768b65005e58bc436900b06664aa42d28b66805f201c9a5402d8002443c42a90f88057000c85f80090052067c09682a10c2e01dc5d7885b0ae22ed4a3a815f063e2e4a014cb3705422cc2004c003217e0004887818b035a43e442a807706c60aac15080530eba44141d48b7b16e605bc691818d0fce44d4000910f0eb2442c39a81ad026a104c004802916b64b8404880811e9500a620981352aba02447a58081010e2cf42668b3a801306b409a872520ba01dc5ad8b2f16c6021c0e68b5f10da2d82002c75d0971000e0008369221d0006001802f0002084c1194001800642fc0028001051e0a2430b8feb21120e5487c40018002441485f8741000600dc01786fd001100160018001220a00dc01786fd0eea568c10c95b51e9645d47d38539084e4402001d0f9000600048829063005642fc3a08037005a3d2c15983ad00520a3401786fd1db23b74002908906ea47cc37f88430076016c2f7888706223fb201dc5db10860eb40db877515e61a8c347801b110a27bc30f8ae4800b02b4ae6945516ea253457191670eea1a8c2e888da800700b47a590630056000488290bf0e8200dc7f5914b08221aec001809f211200147d3402da0c600ac85f828d000244143a0802f0dfa568c3ba8b74805300bc8ba91010002441401590bf0e8200dc37e8b5d0eea2bccad181c71e9600a420f8d6c805708cc01d8f4b0002441401b802f0456442c892842300563fac8a584110c02000c73f402b8002441401d8f4b005e08ac8858423044e438c01b802d1f4e00ac67f856321120be404b402d805e00ec7a58001220a08ac892910b0be64404326822721c600dc76c8edd19fa4cc40509089025a01ec081802d200d00ee01d802e80132d2c90b8b74800302cc85f8037001243e40009063007e010a000c037001201045ae876d221600047a5802f0be6100a020c0b3217e00dc55c800916a20aa45a5400980122ae405990bf005e1bf4020804d0432418c1468b68809b01dc2e98bb110ce218442d8baf17662ed42b78ab1126e057c1a48b92808302cc85f82af016642fc01780410eda0864831828d16e9010605990bf001243e455c80011e9600bc76c8edd2216090c01f8feb08764404027864d0082122453d8ad702fa0ffc294885107c1010676c8edd06ea100452e403fa7fa151c1ba40098002))))) (q (q (q (ReplayFast.packedGroup 6 0x27405883c916be02cc2ab8aa50b42021c04f8c00816742d44bb8b5e816332045f6808719f5027600195b30c1e45d43258a930cfa007c0c08109030a05bc0d381a1078e56d402391c300f20f241e188810bd62084b1985a1013a02cc5f6818d016102ce15690ad1d2211f204ec01f000619f4ad9860f22ea192c54981810212069c04e40b197162c9c6598cb528d232aa03cc3c7078606ac0598003003e01440e380b1079201e2058c0b115d9027e552818d065a31da04ec335025901e61e181ab10d2000c0598051038e190432380bf034e06840ef807915e602741018e61013213cc064409da2ea2abc7749455093a0274382809f0ced01e600181df078606ac00f8869016601440e386410c8e183430580bf02de069c0d09175036e1d7439985e914920324101844300f2061c7a740c9834e000c413933b052225341ba40bf803e06140c18097088a0ef417840b38356007c001864b05c60bacad983c3088902c60f191c880a3011c025809705e101365e38bc5177e53745c040038786000c0d5801e8007000c0c08185035606840b781c5009a011c1e383c9036e02c46e4918d1c665934053811b23b2515471f82e304a6009c4968cc70c2a02fc05980512b46304c06487e7134e184413a8ad881930b540c2816f14ee0d9401540b3808e06dc0138489230a0c54783888080a305bc5428051231a0b8c23082d5038a07a40db84950166165453b40b380fe22fc31980b30d3e19cc31a86871ed2228c4998275138902fe23081d101b6459c67a84cf09120f7c45f80b304ea18d43438ec3098238f2059c79b1a3a38d42608e908163000c412947b07920dfc0ee8aae812720dc52d8ce0809b0c4c001c0030356025cad7801e800706ac1e383c9036e007c04b80b1017e07141bf92b31eca1b34001887b14b6467cb5082eb10e646fc9f0849d185e4bfc0564003803e025c959800305d6499a001c1c5003e06dc05f888f016222043478735012e0dfc36685ad0b664acc1af81a1078e0f2417880cd2cae052402680930166000c139809c816709dc04e40939c8218f4863809304fe0272049c6290126415413682c70fd223f44b58156809b007c04b92b30162052434787350ca20dfc528835f03d20eb48de8217093e076c3ba80e50cd210c42c58413009a18f413582830d0a02cc4c4898f122e22841c980c904fe46b47ed404d809a0272066c153101e051c33440c99f2e3e544168f8a817f025c8c6801e8163025c00f881b0786463204bc2e305c2007c1e481dd06ea0decb2b81890bb60b42040c4fd0161017629482e105c60f240ee801f06ea0dec02e81c3038a0f240c48401059d01768ba9183059d0136139804c803f0f2405f81b7012e023c00f86e7191e19f40d381a10786077441d883d10be21c4178810f0fce017410894e501022fcc5a091bb171102062e0912112de0374901951c80bb07640b6401f803e03341a780bf012e023c1e181dd00ba095c245818105e21ce4040854f00fa01fc5f28a4f10f6306c12d84f51ad102060c0817d0786023c04086470b5a1b0464b8869047502062418cd3268d017604b801f019a0d3c0d081e9011e176c02e87530ece21ec040818901d2032423f845908aa08842588e070cea0a6c13c40c980ba025c04785db010206240878767092e25fc2554081812e0f0c04785db0b6a16bc2dc85bb27660d4202ec0c9012e007c066834f034e02fc0e181b7011e176c57e919f2906220407086c30a5205ec4a9805d0101032604b83c3017e21a4a418350803f02fc04b80c9078621a457e919f29061b04361801f06a10326066834f017e07a404b8647011e0f0c0ee80c914be0bc4acb873901ce1f8c43d87f9233e0d442ed84610922122c0be8c9901c6424c71b8edf1d92066c76940e39c72038c64340e78e72297cacb81e908c222045f286e50ece1d8472c8acd0922120c9a38e39190e3b44071ced518aa3b2a064c0bf012e023c2ed818102f6038443d80c881c3467ca4186c10d860de416e85bc8193060408780ed078603240d38097011e176c4408c610fce170489089710d1214641ec824b15990326066834f012e02fc323808f0bb603243c383c303ba0bc47638ec5030205ec1a890930a5a21ec33b8bee8193038404b808f078643ec7638ec50192124424191cb1cb24d1a070c097017e191c04785db0916121c0648e0704961aaa064c097011e03a406440cd812e02fc04791c314e6032652f95970925020644a812c80bb020402e84c6817f0c5c1e48097011e565c52f80e9078e077417740b9a0f6097c85440b38d1a3ce2058c0f3015b02b405894bf1f4502c613f8d80815b000c86782731f6102861e48aae812f0284adb83c901420f0c04b809f0139028e24d85dd2ac902861e483c3155d027e13f8273218d027654f8f9e812f00047ae8ec71d8a09dc23b8f9e812b3e9413b863c81273e6413b90a4810306244d185b901122b9a03dc31700d101d622c96a280db1f0c1874069807620ec0168ce3057a01b201dc02d057a2c8a016c6ed005a01a45cd402d8dda2c8c3b786f1005a1d7c237402d8dfa1bb459182b7007607a406c87b910da216c39a8461105220e4904802d0c521adc370897d266d00b63378b2313c20adc0f48461005a01d42368c4b0102120403d408193c20994493407596460adc4f08575253e) (q (ReplayFast.packedGroup 6 0x21645e1809f01cd02c695e8c3c813f067c0b48bbf163a15c404f912107de54149a687e7178a2ee426a881519e62eea04fc0eb16d60aa40cf8b1d12f6249405991cd07722f1419988591785013608e85f080370abc1e94007813e03ac058801b177e15c400380310a5201345ca87e7142602bc40991210b8225bc4b892f5121a4874902941b108a21b43e487c5178a0e34a5b89c10c621adc5b5889924de0a2447e816726120d9a08fc2a916d502c607580b10099046e39d866b0fcd027e02680eb0162027c075801b000e00c42948bbf10da046a04fc0e3167101ce0cf8b38809b2dac039800701d6027c0a0811f009a00c45934141813e05040a4c1a90259050604f807301d601345df8709000e14a462991211a4625bc603921d16b2529a084c3b91d1a352a07ece852b9d027e00380eb013e2efc00d886f17822f1407580ad8722404a04fc0ad000e03ac03988430bde00c41ea80fd19422e2c0c6809f1b6614c46df40fd800603ac00385290aaa05bc421889f193e324489082cd068625bc4bd921d124a457c3e78ca518f6177495c895b0f5a3efc73a951f0dce1f845b840ad80e6001c07581a316b22efc1ea8b8080e703ac039838b172901ce05680eb00e6068c5df80070212341c07e886d1add0426075807303462efc40983b71236243490e88450a661e642c9836d04922daa056c0eb00e6068c5df80ad1ab22f12056c0eb015a0e446b940ad81d60e345e24073800e14a4075807303522efc05681350212046e0e68d732ad236e2084c7e7000e210c436831103522efcab48d230e12341a056c07303522efc64a8109193e4484056896f19424874a9e8c88821314a400340ad81d606a45df80070aca02b2039c00701d601cc00d8bbf02122b14a4b839110da35ca084c0eb00e6006c5df8007180e32542b880ada81221b465240738006001c07581ad00e635bc64a8c3d022a17c44378d7280e703ac56280eb0716204c0568ca0800f03ac5e180730352046c003800301d62f0c039801b108606a40d180b102122b0a08dc00301d62f0c039801b108606a40d180b11586050408d8109aa4604220a0c0eb13a2443462c413b8006206c0b785d10c26567caa994d682731bb412f8000823f006c57a411b81d6301c65181a900e504260758c8913a2343a07ec9bd20220aa429985910f3103e62738cf50a9e3b9c750802122b903ae0018ba681cb1ca4304896481271724231404d90862efc04980e50aca013403980f7178503960cf816f177e1f9c89a818d1671024e04984750fcd024e42180e507ae17740398bbf0b8215940cf81031a2203a407583590f5a256c3cf82f5006a470c323809281d7328c9978d3a81d3000c07b888880e72efc0398087167101ce0cf80e900e604b4a918b6a81d32c74063c8132ba101ce5ca80e1178100c607280e1177e14a4074886101ee03ac0188c59039a2efa018cbc500622b5456983910e0100c61f7897324d625c4902868912de487440385c50ae20d0c1668b590e6a031c3c387950f1a0bc407692810a761fb428c813f02821f241e68031065e01cc35183910a6235645568f6904ee05cc7d2407398f632ec694870f02c201ca063c3ef12e248141c88d6080e70fbc4bd892512de34a465b816300e632ec54480c7267101ce19787cf118a2a3403940eb9b8a03ac6dd40f782060752075c5c50aca0e448338d1281d303a44308bc681d32efc07280e917021f2c5e28833025903a64308bc7033e14a43f3912112de037490e8b8124e64a3465240e581c221b45e140e1977e1f8c01980e5178e0384071c19f025903861338b6a8067216c5e280e70fc6216c0718bbf0066038439292550a961efc5c094eb12e625b419387b1291a1e1c9e787e681cf038c59c40e596722f0c071c087177d038600192a11115037e192811711fd033e9f580de819b000c1d0880d071a52a485b891b123a0afc7d988ef240a43dc678829c81930e344af82a908c902c61578bc0815b404464440339672000c01980ad10521f8c4424033833e02b40588b81016600cc5df40bf8006222a019c12d0ade00ca059d2bd1729014e3af805281632efca7587b112f61e1c3c88925275a2e543f38821073e05a42f6850b0bae279428440ad83462ce2050c6df0001027e0018ae0813b04742b883252b05007e00f809985e61ff417640978006208440d8884811f254c07540818d4e1dcc1ba40798bb61952034c003036e06ec034405d828e0622028d455070d007e07482ee8007000c2e783c707920bb4177818101d230e2001c3c90006007c32081c700f20d4c43e87f900a1007e02e807900060274040887b22ea30241e1887d012e007c34892b30939020604c809d00ba000c03c835310f6027c10190d701422ad4047805d00f20d4c1e1887d012e0c346ec80808143000c02e809900f20d4c43d809f1c62080a04fc08f01320274001807922ea21f49388c0b0159026604e805d000601e41a991750cfa568430586470c9639041e1887d10ca21ec04b801f0d224acc1788347093a053c15d8099277e558404f83290259027e5c58535019d027602e80031dd10176001807910fa0f0c02e91c30141017600f805d06fd01e60d58079000619f400f809d012e56bc440409d878e000cad9864b0c1e56d402391c3003e01e48ba867d0342069c0c08a930212) (ReplayFast.packedGroup 6 0x16bc2da85ab12a60224042805f1f1e147c8c24055890e007c2d582e70d42085416d82e90fae298c73d806124a2461200fc00300c6004c00780550c8a1b94376848d0ed2007c047809b110a214404b835081374f84ab280ba812f20844bf401f80c6003c02a80130ed200ec0ca876912fe025c1be8357003d023e00181510aaa466a040c0030865018673d91b680ab000c02a806109e6018c009848502a2155423d85bd230a13243ae80810a52000c0478e131109023e428884d191501860018013233201542aa8151009e19340db800f00c6176c0c48d2d00ea028c07f810f05c20b9c17586992962115c4a080890d4a1abc9938785110a45fc31281db0cd9015600989e128aa34b40018013170e30e2007c003002645d40078487056e30e2007d1750026003c01d8769032a5154696403bab5230e40f5919a801f000c15b8013233219148ba8063085252ec01d814512fe005c007888f06fa025c04c801f1002546c8db965707ed00ee3b091988027053c2d685b3092212042448049091e018c00981b70c9a45d401d805500c227bc447881d01ea089ca158f23023e04ac17582e30f664fec67c9207088e1abc04d855d016a023a095c8030d5e4d6208fc003110903d600185ad0b662bdc3638e59110a02ee35183570f050186031848f0922053c009864d22ea015401d84810092018433286630e421d7c0019573036e16b42d980bb14f226d40a583ab15c6374c44282db05c621ca030c01322ea1a3c03184890922053c326803b036e1dd411382131e4646dc8c2852b0b5a16cc02480bb279e1ee408780f5109a19b4030855d011d03d6001848f25d622142cb852910e619b420393fa80ab16b42d980f48077053c2d685b3091e03d4001801327c245d432681b7029e12442448063007604ac3ba811f0cce0152095c0030d1e015208fc0030076004c9f091750c9a06dc0a788050922120424480630eea015442786fd2a8e221440d8839023e0cfc1d28aae823f000c9f091750486155c21b80070256369c6cf8d0b023e36b2095d00b02560e2c5d0412ba9ea2ff201dc01327c245d432681b7029e018ca1582130ebe000c73d80548027000c0a785ad0b66124424780d90c921df434b801301ea147401d93fb0b0a1ef2009c0030922053c2d685b3091e018c07a803b025614a4001888500262084660412b8176000c24882b701b24fec352848f0092053c2d985ad01ea19243be803b0f7a21841ab848919f2018c095842d0122054c0c08c3282a7000c0138699035a29e416987d3225904ae67c9149088e09040138699025611220a7c003092212042448049091e1c6c0a7854f0a22142c0a88dd504ca06ec05380d9056e009c9fd808929e50546285807f2309053e0018481091e15542de414b80060e9c557404380061dd4021888482832ccca2c8b348197032c26a870b1b22064c0c88d930a7e16741cb40eb88f2167c075411f8ada13441f693c90bf103ae065847903224a942cd88cd0a7a06fa070c175073648c2059c00310523e1c37e861c8157215442880aa81634ab426240a18da62102039d21913721af2029c333249100c63a98052800f001c5ca803101422c72018c0eb016602c4039803103462efc2b882fb066621845e140b3816201cc42d8bc4806300c459c40a180e600c4058800701d606a44308bbf033e3254651856f016632941c680a1193e51dc94540b38162216c03940a1816206a45df807310c200c40cf8ca30ade001c64a80eb071a30d2039c073178100c603980311781027e3dc937f258500c601880eb006e2efc4ce8087016221846874031972a001e018800680671bdc1c880a0806301cc01b8bc0800f01cc5e0800701d600cc5e1803101d5001e00380731b8203ac07080311b85020e3e181c080e7020c03980b101662164075809f023e0c94096411f825a02cc07580b110c62efc157811f07222f1208fc0eb0ae20eec491924727a62f12059c141000602c42f58735034602cc1cf824d1bd2222a059c0eb03462efc04f82af016635c40368c3c81670504059811f029603ac04f814f178a2f0c19387c31ec5053e0a58141013e067c07581e500da2f0a0a6c7c30039052e0588859178a03ac0a0809f25a6067c58e414181062ce204fc09f1701039694e882102d217ac12696868107027c5c080eb010610645e180b101ca21645e240e581ca2c742c48a1501d6020c2f7873522522e540b7818d16d6047c6068501226a2ee44db87e7089a25bc2b28057177603744ae8b532db61bf4073c0c1150d039604180eb055e0272041c0b1177e218c0d480eb025a0c945b592370552246c94b80ef178602bc041885d178902ce0d18bbe813f027c058c007178d027e07580b30282027c0618bbf035202c4b4f8b1c816303ac0a0809f01ca2eec0588333022a479c95e8d06816302cc0a0809f01862efc0d480b081cb0504059809f01862efc2e881a903161f8c0738c3d18a2295c410834902de0e741c284e708aa1b2c07240e7813e050495e80e6813f2ce40d1809e828305040a5809f1671052e43188ce828303ac059814b0352218c62b92bd1ae20504a36411f823e03aa0a5c0eb177e114c059411992ae05941c6880d19ba0ac49d3924d01ba243408c920282830aa468740e781ce341a059cbc510ba02ca073c0eb055235245ca40b3978a))) (q (ReplayFast.packedGroup 6 0x2e2c5ba818f037501060d18037012e217404d804f006206a409685770bce17bc0528171022a0194278804110a25c4c03780db02ce1c2c7178a051192232c344926b02021f9c049817d050e1b6c7f94065835204b40528115009e00dc04b85d1000e019407f839d01ea2a0404f4065835204b40528115006e025c2e8832d0f86019404fc06f09ce11540554081835204b42e885812832392c09940658bc2134c1fe87e72402150a018c081174201945fe8031035204b401b812b034621745a28bfb02b251b2040c06517fa4af45c6803100ca2ff401b81ab0256068c5a2804d10ba2fea032c031035204b401b81ab02560abc0328b8d259e17ea032c031034600c401b81ab01022f743838065168902060188037035604ac1578843035204b404081a3168a045456285f117422fec40d816f0346174430980430bfa535a040c081021e142c0188037035604ac15781a9025a17442f381a31d362d1408a8ac50be22e8494d8bfa810303040188037035604ac15781a9025a17442f3808103462c3c5a28115158a28142f88ba101ba2fec0b7881b12b2246c1dc861301f65a344579346810300c40d4812d0fce15ac0608037035604ac157884301da042c040858109d6018c0d18181168a04545628a051742232c935813f00e204ec0e791688103001c07687e7006217440408bd108aa139c0c093f4810300c40d4812d006e06ac36e84d91ab629a44a881a30b3a03749868b4480cb03ac5bb4055826a0512018cbef0256027c5fd8031171a01545d092d3025a067c04f8bfb00aa2e844068031171a02045f7812b168a4f746f789571192097c90289c080ab04ac5f7809f17f602040188b8d00aa2ff405f812d020a1f9c0cf8b452242517c4b8859f240a063403240bf82562fbc04f8bfb010200c45c680b787de25ec492923e80ab3bb40e6403197de027c5fd85c5010201545fa812b016e04d42b883ef12e225ec90289251a062d7c05f8ba100622ff401791e1028a1b4c3c3839b143a036205fc0b70256027c5fd8bef07de25ec4928a0316ed02de04f808117f601545fa8bef025604b40e68bfd033e2d1401887e5174100c60188348813f04ac8058bef025602dc0968571013e01545fa8a3b0f320edc2e085c312461f9c5e892470a4a00b4a4a81b3269902de04f805517ea2fbc095885b033e2ff4a4b8b44813f177402a8bf517de04ac1c58ba102de216c23a8bfd0fce17042b2809f025a067c0818d11168a06349978b8d059a33dcb268e74813f2fbc095838b1742015423a87e70aca2fd442d8bfd103604d41e98b8d01c2051202acbef02561cd405b812d035a2e3405f8055174211d40ad40558e6a015405b81ad017e20542ee812d02562e3419282af17de0e2c7f092d701da1f9c04f816c835b04ac15780b7025a1cd402a81ad17420e2c2768b45074203ec85b41ad8e6a4af402a41839402448400391ab0fcd02de5f78735030625ec4928971127e02fc2ee805502565be45d0819f02de0414a1c8d11168a1f9c0c68b8d016e17042b28bd1035a136cb6f4183940244840c14119a25204620c1c7e7000e25e4a748bd082131c24084415b8fce44844bd89252a962dda0abc1830169019e0f48157054e056a00bc1b9001a005c033845e839f068c7f880da837f0e2c12482a120d506f61c8925283771f0c1968577022a449c38189b101ba4a5c0c9828b0f6906be3e887270e5227a454141ad8b3a163c9b3911e835717bc02d886317e9069e2c0843e8007000c2c641a5800608f20d0c0030c2d066e001833a80ef000c03b4197800611ca0afc00302bd035600180d4832b000c272419180061f320c4c003184d061e0018af6830b000c30e41838006305a0bfc003144505ee0018c3e82eb000c7c7417180062faa0b6c0031b39059e00192fa82b7000c8c94159800631b20abc00323e1054e0018554829f000c505414b800628320a2c003035904ae0018bb281ff000c5bf40f580062e4a05dc003175d02d60018ba8814b000c59b409b80062ed204cc00316a1025e0018bb080df000c5d540638006220a030c003110d01560018888809f000c5b4404980060d72021c0032b3d00b600f85ab0b6a16bc2dd8049009e1244372802d02f252ea016c04f0dca1914243802d22ea010c35193e114b602ec3a987b313d2461420391b7042e19b2021c003009e1bb402180631109013e00180490086007c2dd806300aa4f7c61c84f30c9a013c1fb92c30a522212024c01f02fa000c3b48061003d00b60248769000606dc0dd802d037a010c00f85bb0b7216bc2da806313c2221454880988087010c3b480030086007c02a8061970e4f7a02ac17d003d010e42d801f0092010c8ba805518722c8c24480610e3a21843ba95f107ca30c406c40558092010c8ba801f09221b9403094ba80930cdc24884288087007c2dd85b90b5e16d42d580430dca1c7436889f302de007a021c01f0b7616bc2da85ab00861bac32681791645010e00f806110b6018c430805509121244024875900850126001801f00c201542488b23014a122402487db0b761dd478388570462086434791850c4a1e9caf296a705ae14ac01385490a9a0dcc03740618b7616bc2da85ab02f101563ed801f0b76018c1ba94bb0ec21d4c027885700aa01841218169000605bc4a981d707450186a5d8003009e) (q (ReplayFast.packedGroup 6 0x3dc485b87150ed22f64016913a81371f541c6880d025e21845f68d21295242dc48d82c1121a0d2c18e831903920b0c066859306d501960d180bb007e0e345b9880d06be067c096803127e22fcc1d08a992b9a09248404061834602ec01f8b73101a02a45e6405783460182021c34321e900fe07087e7007e2fc401b80650356032c5c7804300ae2ffc04d8b792c5a03f201fc04300ae2ffc0658b8f01360194018803f2a2e0d5c5b040e180ca0562065c06500620d0c01f4065807e0c8402b8bff013601945f8803717ee57045bc40658fc6015c2f7811e808700fc04d812d0352010c018819f01c20d045c74043825a06a45f8803f069a0d6c5c780e716c100fe02b8bff007e00c404d8b7900ca2fdc01b8bf12da2010c199962f0771010e5f880430316015c014809a80cb010c01f803100ae2ffc04d952301c5010e01f803100ae2ffc04d8b79008617bc01b81a900b6548c0964043968e00fca738030807f2de402b8bff00862e8c0328bf72a7a276c92391ed0a521f9c8908bf1035204b4920803e808701945fb805717fe026c0218b6101d62e3c5bc870901960cbc5ac8b0281d72fdc02b8bff01364b94816891a8087010c5c7806517ee015c5ff85290fce03ac8178bf081d7015c5ff81a9025a40b404d8325123648dc5bc404382de01945fb805717fe290404d87d501ee0b345ac812d02622d1c5bc962d113e310c3848bf112a2267c075858317be3124021866f0d261d3c3fd91d5099236bc543404396f2015c5ff8b59168e03ac5ef858301ee04b4294816f21d61e1c08080431b5e044c82189f082271f9c5e994730b8e001a080c7e70ad6045402b8bff148220142db888f108e102c4ed91ed261a064c2c980c10a2e44fc8ae96708197015c5ff812d019606a40cf87e717e2348c5a3406580ae2ffc01b8bf100ca2e3c080812d01961f9c0898b472ad203dc5d1411381c6040629487e7006e2fc404d8101174644844bd892514062de2080c0d300ca2d645c740d3806e0152032c03717e2015c5ff809b00ca2d84073857101a60f4a073c09b0646015c5ff80cb0fce15943d180d3854a2de2032c1e900c9032e09680918f664a2a032c05717fe1f2c04d803717e21cd42f185290fce140c2e0856522424cbc4b78973168e4a5c90e926b033e4854424812d10220c9408b83d32576050c79f88bb01e235b41fe891280af026c0328bf116f2044c5a38141025a034c5c780e1006221845fb80cb17be162408e8101148214a43f380572242578c5b0896f174602440d780dd031a14040738192822705040714101828204b4080886117ee16240698b8f01362de40328bf11482067c081835927ca14a45a393ef02261f9c06595e3224217042b2805717be2e8c4b7897116c206bc06e8689032603046cd80b082030404018414181a62e3c04d814112f62494b17923c82b314a4018414180ca2fc42b8809b16f2034c5c791210bea1f9c2e18bd30282477400382a1140201b45fb8861006105060328bf12242511a088d28f2699034e0698b4700ca2fc4088813f810e00c2088c0d3168e026c5bc8111025a01945f880f7133a2e8a088c0d3026a0514032c86300c9034e04d819f074204b4069803102220ccc18f833f17460e2c86e40d390c22fdc1d081a317e22a64060819f025a04bc3ee85eb01362de4b16813f0696463c7ce87df039205045ef80d302b2060c5008405000d0566520896f11de0a7437e8eff0d321dfc40e414189aa1c2c9a688f1053904fe04d88612c5a067c0968b6105820cbc1d08343215504465b08b790fc601945f895070fc601945f887dd0bd6026c0cf812d1b1215dc520891f124635349238007224217d49a687e70b8613240888bd2820306a40cf810082772cbc5a6841916b504ce2b487e3028a000c92d810b17da2d6c33d8b888217021c96b8b2f05622d0a082c787028a4a2c3f387910203539c5a34065806e29040328bf681f32d6c5a78b632ad22cba070cb4708322fc2064d1e318ca0ed204fc1a30fce06a40968031014a027c1fa8b48813f06a40968031014a27ac3f3879100b2027c8ef82c3257a2ccc89380bf9362014e94b8052813f04b40528333006e027a055c579012620a42e880370bce1b6c1c88001258a05a459a8b3101f60a12049c1a903f604b2032c05910ba068c0d4812d006e00c404d8b4700ca024c5d14065835204b401891df0586019495e8b8e80cb026c19987c303822de202cc031035204b42bb85d1006e17bc42e80410666068c0328059168e179408a80c517a6024c5d1816f10420e745c7819b16f21f0c6b592a72362479c0e0891b123e16640b0877717be0b2c4b6926b22c203e447d894f09bd024eb168d4880b30104018885d034601940d4812d066600dc02c87dd073a024c3f381fb013f2cd4915838d08ca581a049c031035204b4199803703f62cd4598922b071a03241d98b3b123e29fc4b68c232bae1fba02cc0650352084404985f10ba206a40968211013e1f9c2bc8058813f0ccc2f881408127208404987e7013e2cc40268b64813f1e440d48211025a15dc15485f123622cca049c16f0352084409683330bce17bc79b809316662d94a6791e719e62e12049c7c3035204b41998577006e17bcb2b95d32b7e1e1c240870324560aa41f44065835204b401b8b4317ee5a7c5cf816f2872) (ReplayFast.packedGroup 6 0xc400f8043000e29fc3f38bbd0f2243ea021c413009d00e60178031002e02940a58077007e03fc02180370082025c36d803901ea0e3c0408001000e2f2c027c6a90cf243da01cc03f008600dc04b86db005e052c03b8041002e029407f811d0062007c2f2814f2c66477c16180390d563bac410816f0bb611c201cc1a9025a0cb42bb87c308c2189c3dd87e70a0617243c894c9151e523401c89b1136626ec94b8a59240a230c180882f0286196c40588091a564e0a021c02f006200fc0af8194805f007c00b80a500ee218c05d8043005e025c03b8863007e02ec2e28017014a24540274043831a03d2017c86100ed007e00b80a500ee00fc00f802f0256218c4308156805f02d403b80c50bde13340ab818900de057c20292a1130603d42d88a75274e04b200fc0b5002e029400f8031018a00c400b80870149007e01f807710c602ec00f80ff0a524af43f380f510c2010a00fc07710c602ec3e8803f016a172c00b80a505ee14a43f3856528c625c4344801f01da040c9fb851b025a001c3c3802f082d007e03b8863007e0bdc0af80bb0a521f9ca318975134202d404b86d901aa1f4400b80a50dee013c07d81a1219e1d44280922d0cde007c1ab8a7b06de40c40968e4329fd007e754804f05ee01dc2f590f30131005e01f801705ee007c0d1815f01aa015c0ab805080af01dc2ed838f01ca03d2028c01f034602ec00b82f7007e057c0ca812b0a521f9ca3189751342035405a805100ee068c0af809701760e7c05981a1009d01461c780f4805f0c840d291bf0131007e0d1803f002e007c017805100ae2e74a23838d01da040c7bd812c80af068c5ce80e303460e34192811700ae00c42bb87c32b921f9c2eb92ab00e6193c930891b0f0e15ec94b8a93000e0bfc33c82c317da0bcc016968080af068c29487e70b9221841c68bed0a5e4c4a028c01f00ca4a741cf8451034601440c286cb0dfa00bc5f68017033e04b41928247160e0b0c01f82d516e6348491b81c1123624843df87c311de268402b803105322f340e586d916b61d343bf89f92bcd019601781a300a22fb400b819f025a0c94076810f0fce15ac7c28b7280a3007c4308031002e1f0c0cf812d064a2c1c161803f00a21f9c05f948c80a30e7c2288064805f007c00b803f033e04b4017839f08a20144430803128d21f9c032c0652cad014600f802f08a20e7c01f8017033e04b434080ed0bde01443f385d700ca05d2028c01f005e4a742f7839f030a1b2c01f819f025a005c34080ed28d200c43e8805700a200cc5e740518d0203b494e86cb28d200c43e8805707de0c9408b857112e649ac0a1807112ea26844bd89252a9601445b6405788a24a741cf8169068a297c56e8afe80a31bf46c1895d0cde0a7c1588b4b06ae0674122402f833e005c01f812d064a0fbc4bd892525a606f45b3401f81c600fc1c88017007e503c00f81a317e5007e00b80b7007d005e0d1803f002e03fc1c88095002e03fc01f8b8900ae14a43f3912112f6249400f89971715007e07f85290fce44844bd8925033e04b400f8b4d0f9e2d9200fc5290fce44844b8920510c22e445848787033e04b42b5802f0da605a436f80d901362e0c2ed801f00f24f0c24e82e100a1026e351835703d214a43f3912112e248144308b9116121e343c3819f025a15ac01786310da61cd43f189fd13f605a42f680af0dbe1b5c06c8b83038a176c00985971046200c2a28a770ca24dd40b990fe812b005c07f803f1712015c29487e7224225cc49c896f243a067c096856b0b921f8c4fd80af16fa0e34a3a89370da618c43c3878d01362e2c0658b911a4e1e3c3cc92810dfa1adc190826f065e0a7c3df853d0f924ca4351818726ea001c264842502e60252065c5290fce026c054c8611715026e07f838d224225ec49294a916c9015e00b80ff007e00c402b81a3171253ac4bd8925033e026c096406582d217b4410929d1e6e1b3c032854b2d5a1f6a032c8210c12504a02bc01700ca03fa00bc19f025a068c09785ed007e015c2e28571002e01dc0a583a115321f749e989712cc60c7c07a80a90062032c2eb810f02ea2c3c08680071182026419f918f004e1b5405e80b4819700fc40692050fce0e3ca1040a9802e01dc18f80f500ae00fc29488610fce010e8ff8096802f019402b803f033e04b409780a906862d6400b818100862a64ae68861278a0b8407d94ba808714a401f87d50fc615c42e290670fce03b44ca878d0f2a0fbc4b8920512de48742b885c5015e2d9c4fa8b7b101a51d43c786d3065e1e64940884716960a7c08d87c90d6e30e49ba8bd70129005e5ac834307de25ec4928971240a25bc48685710b8a005c0218d61005e1e1c17882c301962d9c1b3825f0f31032e2b89066808747f45d240178a521f9c5ac83ef12f624942b888610196426c501816907420d0c7ce8017025e347c3ea804310c22a645ac8b9f169e0aa43ef877f103a18949de86fd2256257452f8b9681972d9c8ff8b748153019402b803f033e04b41f7897b124a00c404dc333076901961c8803e80c303b4087929480af068c02b8b9d063e2d6408f405783462dcc05d803f101a0e34030805715322fcc8088bed00ca3dc437e8715294101965b982a10175015e0328061034602ec01f838d16e603040cc809b17e6015c15085db0176)))) (q (q (ReplayFast.packedGroup 6 0x2d3c0c893810f722a4c00388c10b86003c5cb4039a702001a017c01300620074004801700ee067c096802f271250f44ed924722422232017c077003a067c0968017173a2d3c890897b124a1f3c5b3401d802600c400b801d166a021c5ce401d8012004c018801700ee4e244ee8925003a1f9c35980f8803b002400980312712277449287c100ee007409694f12c521f3c598401da48a002a009c009002e004c00e85290fce00a40178b3528f22e72017d1bb1c8e2d02014c009002e2ccc5be95691711004e009801d0052049c2bf810307d500a600b8144803f002400b8bed0afa2d0a00ec00b10da14a43f3801700ee067c096801d17da2dd45ae912124461f3a00ec0770ad6002400b801d003e2dcc5a591392241007e03b953d13b62774923892522421f3c5ad401d80ee002400b8b9d169e2d9c158832f0211004e3d6800a8013002403b8017174a2fcc29480290fcd0026004812d001600c401c87e700262d8c9c080071a9a247c0174013803a00e43f38009002e007c5a481690016064408787b9067e05b42ea801315ad007601c87e7001204b403b80310666005c5f98571003e2d240b4800b0bba2e44a56801d053e064408787b902da17549bf8ac100265a0201cc077002e2e940148bf280670a7c96b402f80ee36245bd4029a24225ec49291fc8047140c2b885df0842106c2118a33026e4d52004c009003f005c5f9813f002e2e9400f812d02ca01dc5f9800b09f221b43f3946517f1007e0c58054802f01dc2f780370352016c0968017003e2e9492080dd12365be200fc017035204b42f7803700b601dc00f81b50061007e437800a802f002c00b886f0061005e0d18017035204b42f7803700b6474403b401783462d22005c0330052007c00b803f00162ccc4fe8023007200c40618333171200dc0208b8b1722016401791df0f0e0b7c1c889c92c1100e6014800b006600e4021802900162e2401f803307de25c490285c5004600a400b800b1666390c0c68b830db220bc3c3802e807300a40058017166600cc09a8211009d008e014801700162ccc019801f007e2df4b4f92410062037448d896f07de2e2401b886300b647345b2400b806604d400b8057001600e40a2400b80ae008c0268033003e0c9401f80af10c64b2c5ce800b2921015e0198017026a013402b84510066007c1928017005204d4108803f00621f0c0a2805923be0b0c17f92971362449ca46943680470134019801f064a005c4f5806100462d0c031886300b200c48ef87c3058607045984063806604d400b81448047008c01940618066007c00b803f166a4b4c5a0886300710136019801f064a00fc02688070f960e44908404d803e00cc192803f002e2d240148135042200bc3c38060805f00cc09a8017005e574c0a240338052007c00b803f025a00cc0268063039a2e445a48419006214a40c687e717aa4484a2f89710b3e48149784063825a040c01481a9171200fc00f803317e649cc4ee892513aa48144038063006228b4026839125e20ec45e68b5b27d20052026c12d006606a401480172a4204b40198029003e005c01f81cd17222d245d284192bc600c404887e6806701340198030809b01340d48029003e005c01f80c3166604143d84033809a14a43f38861224225ec492801f007e00cc4cb8029002e2d0c5c5818d2bc62e7a019c01f007e0e4437b803300021b6c5e7404d802e06a45a080291712018c0188861009a2fb2031c01703522d040148b89023a007c01f8327020a01861c880c8805f007c01f8391005d010e5c58023802e034a005c3250ad61794a2f9121013a1fd4340802302c625bc48180dd01de002a017c7e70052007c01f802f008601340308b7d2d3e0464018886317110186021804d0ad600fc2e481530052007c00b816f1042018c2f788630062533c3c8833300c227241a28ee3095e0ffc88440638052007c5c4901716c9013601f804d003d010e08a8135007e172400f80170086319c3c8803100af218c0a240438052007c1998325015200c2017c7e7026a00a400f8017005e010c1928b8b006e0512021c029003e489c1da805b123600dc5c493a317e500be08a80428053007c014802f10c600dc3f181ab002e00fc02b8b49015a2cc202bc029005e052408a804f806e1f8c0d58043803e17c401f402f8052005c0a28103008600bc00f803f005214a43f3912112e2481409a81cd01ee005c3c394b7166a2e944308453173d010e01f80290a521f9c2e48017028a040c09393e501ee0d3400f8b41173a0e340b2802f0f0e52dc96394af13860b0c1c493c105da2fcc10b886119d500be09383eb0afd00a600f803f0062005c017812d035204140148b4125c228b40218bf32cc60d040818a5f009e2e740b782cd002a271c67b83450c9601460e38a311b55013e9a889d5240a0e349518a8b04be20c2021c02f025a06a40148017003e00fc5a092bd173a05946568b72805300c400b802f025a06a4082801f007e021c2e2856f27a600a44b8920524664af459a402f802e04d40a28037005e00e2020c01f15e200fa01cc0370062007c199803f002e00e45cf92cb168500e604980ab013d00be95e8062803f00bc0188017014a007c04380ba803f00e403b801f257a03d200fc03f071e00dc01f80970db600045e5802f029601dc02080390fba) (q (ReplayFast.packedGroup 6 0x491400187e70206005c009844f00420cc41c5810a801b002c0348001025a002440a85eb0bba040c52f800d00320d5400e8027002205acaf789a30a224cfc4d48287007e01ea013c027038629c200ec019001a0004096810314be067c005800910b601a400b801b102a17ac2ee966301ae009c0e180bd01160d1403d85450a9216e43989027019d0066000812d001e000c005800910b600c40098021066200741a082c100ce0e2c854400d800204b4081800f0006002c004885b006200641a08da1000e003416086b100420cc4033867f215d0086000812d033e006c0078e78801b003c00d8001025a067c005800900d2006401587dd001a040c52f8003002620542f5808503ae36ac54b94d30fb2036c0109551040a06fa00cc019000204b4081800b248a067c0078003002e006c0188013003a04ec042844f06aa448c5389185071600a41938b33010e2e22014c00b0012216c00d8007000204b40818461102a437c79e8467083e20f487093770a0d0076000812d001649143f3819f001e000c004885b003600c400981e9071604ca00bc017000204b40908123024e157c2ae8553003600242f5814702fe29c200bc009000204b4091800b024e216c2a6801b001e00c400988150bba06dc00295010fce000c1c581c30265001609285dd12a6156402e40018036004c0058009102a17ac2ee813510b600740b48001005206dc0028033007200b42de80410252117407984fd002d0106005804b008e05b2019c0290002002c004801b10b604d440a95312c9a126c175816c805b00140148001003a05a400580090036216c09a800f002620542f585dd007216f402080f308b600b4024952f03864e94051402d8016002442d8001008200b40198cb916e900ce0078031026a006c005800910b6065c15080050002003c01881350036002c004885b032e0ccc0368032805b01040168135001e00c400d800b0012216c0cb8005003a000407992ff080a17ac40a81690bba004c01480390b7a116c264833317da34845b98043008a08a418d8442808b0024005801b10b60004014800f006204d40cb83332a5e43ba021c22b043242ac42a8cae805b04d400780310036002c004885b032e0014000802906660b046058067005a00cc0e5806d20a613bc0214041801217ac0058815003a05a42ee80130036216c0008029000a00e42de800f006204d40cb8333002e140427e84b509664a1442996730fce0e2c02040438016002400d885b05820014007803117da2dcc5c482fd16b501069138b73085e3f8c11382c0802f004c00d800b0012216c0008029000a00e40078031026a065c19988150bd6177400b90e10092070c11393a5193900fe171849a807301fc03e93b125fe140475a83611d9d00160148001003a05a400580090036216c40a85dd074204bc54c93bd1aa2001403f92ff1dcd00a6005800910b603ec014403397162e0c5c484db022100a60148001003a05a40078031026a006c005800910b6065c19994bb164620f400b818128221f9c1fc8ffb244e348200bc00b026a003c018801b0012216c00b8196805f2dcc0418b88805b003c01881350036002c004885b032e0ccc2bb8b65029a2dca014c01d02d2002c00488150bd617748b985bd005a25fc6ea40018016002400d885b00522fb4017800100f500be09a800f0062006c005800910b6065c009838b003a05a419988150bd645cc13192270fcd000600580090036216c0148bed026a003c018819700260e2c00e816906662054000883d005e023c549818105ce1f9c7cd907b04ba4b5a017c00b003620f400e8169026a002440a85eb02da12448dc85d515b21f9a000c00b0936000496182e90fce00cc05c4029826a003c018801b0016002442d8197055e004c1c5801d02d220542f585dd005200b474a80750b7a26a403d82e905ce2104241816c805b002c004885b01f500a609a800f0062006c005800910b6065c009838b06660abc07d90a8803b04d40a2801b8012217400540178716004e00580090026216401840138012002c42e8b9d10b62e7c0099121140200e43f3401392f62494004800b10b62e7c07a8013025a0ccc91b8b668027003c01881a9005e2e72007c00b10b2002600980310012005c03b800b10da003c409801b17da0e2c8088b728037002c0098031001e01dc29487e7224225ec492886d0036280c5ba401b806214a43f39121011a25ea007c00b002600c43d6800f06ae4b8c29487e710da002400b8b9d173e15942e0912112de25cc49c801b166a4cbc6918cb71a8200a437e80c117321f548e080b1000e15241fd840b0d3a43ac4f7866f147e159c5cb401b8012004c01885290fce005c5ce8077001e44844ba89a112de4874005886d173e1eb42ee819f025a006c5be91c116ce001c154870909ba211c3a688050141006e2b2801a80270074009802d025a00be0cf94e2805b01dc0098017003e1f9c890897b124a0074199895516cd007e00585dd248a043c0c893810f722a4c0b6802d2636326c022401d8026002403b800b10264e244ed924707164fc409692452925004e004801700ee2e7440980132ba204b2009c01700122e7403b800b248a1f9c0cf92e116824e244ee892507165be45628a8b0272007a007c01d005e1f9c0cf812d02d2004c0188009002e01dc00580c7173a) (ReplayFast.packedGroup 5 0x68c00287c125ce52b4209881b02de177400486131df100260058001198e000c42e96cb29590016005800310ba17bc01b805b00ee0abc0d4812d0666458c93f40038006067c096800b001a001c007885b032e001419985770002002ca26847500121f9c2a0853d0f8644844628b8b12e6008c26e896d1272527c21285152505003e0038001001601dca2694ad00122fcc5c4800f0e6a3484a9c400f80160004a26800700122e2408b84750fce140c1998577001e1e1ca2491d3236226c494b921d25223cfc90a80252435003e0058001289a2e240098cc68013002c00084750fce140c19985770bbe49f42e0912112de25c44b9893f12da49ac88987f322c21e1c0118b8b027a5b8c076800917050036096800f002204b400780770aee002c0008cc7003e51340068bf31712004e0058001103617745b982a1247a037c48f82c324d6530c944400d80ee002c000881b0bba53b4009800d15d249b2009c00b0002513403b8b9104ce2d92008c4130f0e01dc19985770002002c00f944d0fce52b43f889b113764a5c90e9247118644845f98b8924364aec8e991b10f6a03c41e8400f8002002c2ee80e4801b1f9c890805312dd00161998001160e0b0c005885b17da513401740038fc6002c00083d7028a000c0028b4125c2491408180150fce04942b4800d000e3684227834116b622345c48d6b118e247c5f9896d10b64bbc5f6400d800a1f8c9708b41028a000c0058001001a4af442d8b8917da00ac3e1832724fe26e491b400d801649143f3856900022fcc00780e9001a0c9c5c4400f800205bc081834514be002c1eb801502ee5b8c3d487b717b20ff41858b89068233dc1668050801b15cc5f6867922c900160a2800d010e15bc3f180030016000440d83d7248a040c3f3912112e625b4007844f1456001459996fd020d003e3f18003001649143f3912112e625b4043856f165e0cc40078787128a51245a1885b1691003e0438b2f001649143f385c10bba0004688810307ae331c4e391c307f22ccc17a878125f205545a187672e122952006c0870fc6051400180010016001c922800d0fce2cbc89083310cfe25cc4b693f30fde272c599400d8016000440d83d702de17740a99245020634441aa87e7224225bc4b88947127e002459d8015024a0214891815d268e33d41cc881908962cf44b0954d03b603043ec400989ae1a2c1ed87870655000600585dd00122054009800f0062006c000812d001a067c92287e70006216c970808722422cec5a1896f12e2136c008890d127e1a2400383db07e216742cd9457005500460078031003600340058001025a067c004885b25c2))) (q (ReplayFast.packedGroup 4 0x151454140098002000c018800b12b61b1443681531036177400686f50c8a05e400180310a521f9c005800110da1eb41eb85450aa207ac54181810011003600080030062002c4ad86c50a521f9c43687ad07ae1ba4003854503d62a0c0c083f9001305ec308400782a6206c2ee8178800b000c01888590015000e00181a9025a1f8c005800107ae217403b83330bde00dc0d185e7103605bc2ee8005000e16040048cc70bfa003437386ef001e004464b92df2336256434c84090882069c02f80890cbe1e82008c00b0b0221742f7803700b601dc15781a901f601fc2a78e9103d601242488238801f000c2f780370016000442e81a3035204b4004800d0bfa331c2f3881b02de177416696cb0c2639d407d82d915c6054401d400d80b601dc15787e3001900263f1800b000621742f7803700b601dc15781a9025a068c004800da5ce27448e840098f0e000c005885d0bde00dc02d8077055e06a409683330aee20f43818005000e002c001885d295a13c401b85e70016000440d816f0bba0b343098e7501f62b8c69680a700fe0342002c00b000621742f7803700b601dc15781a9025a0ccc33c80050f0e458c3f740058fc6002c000800310ba17bc0d180050f824b9c2f3881b02de331c004850b0b990026001800b000217f43f1885d0bde) (q (ReplayFast.packedGroup 2 0x21b407d8003006214a43f3800b000221b43d6895b10de054c002881b02de17740038e751602066400491910d72003403d806b29761bd4608929b274a00f431d9271079500360b7864705c2325c4ac400984b206c41708604800f067c0058003006200043d6895b10de0f5c36280090c8e010452d8007038e) (ReplayFast.packedGroup 1 0x100161774001803102a621bc4ad87ad10da00140a28a39020634441ac82f5006a470c32387e10019001600580030062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41221 : (runProg 6 (evenMask 217) (s41221,get4 s41221 0) p41221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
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
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h22 h31 h64 h72 h78 h80 h87 h90 h94 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3097 128),(R (R Z7257 u31 31) u94 94),(R u1 Z3 1)⟩,⟨Z1001,(R (R Z4004 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u43 Z1802 43),Z4921,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2491 49),Z6044,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z166 u8 8),(R u128 Z3311 128),(R (R Z7597 u31 31) u94 94),(R Z166 u8 8)⟩,⟨(R u22 Z1117 22),Z4248,(R u22 Z1117 22),(R u22 Z1117 22)⟩,⟨Z1976,Z5204,Z1976,Z1976⟩,⟨Z2649,Z6426,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z492 78),Z3575,(R Z7778 u94 94),(R u78 Z492 78)⟩,⟨Z1384,Z4704,Z1384,Z1384⟩,⟨(R Z2101 u72 72),Z5416,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2791,Z6674,Z2791,Z2791⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3771,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1514 u94 94),(R (R Z4840 u8 8) u72 72),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2273 107),Z5747,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2934 113),Z6965,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 Z3147 109),Z7419,(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4024 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1853,(R Z4972 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2518 113),Z6094,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3357,Z7627,(R u1 Z206 1)⟩,⟨(R u22 Z1203 22),Z4492,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z1996,Z5281,Z1996,Z1996⟩,⟨Z2671,Z6470,Z2671,Z2671⟩⟩,⟨⟨(R u107 Z542 107),Z3617,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1413,(R (R Z4744 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2200,(R Z5577 u87 87),Z2200,Z2200⟩,⟨Z2818,Z6789,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3829,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1617,(R (R Z4856 u8 8) u72 72),Z1617,Z1617⟩,⟨(R u45 Z2312 45),Z5773,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2976 90),(R Z7002 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3209 u94 94),(R Z7458 u94 94),(R u65 Z64 65)⟩,⟨Z1039,(R (R Z4042 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1885,Z5009,Z1885,Z1885⟩,⟨(R u113 Z2552 113),Z6298,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3434,(R Z7657 u94 94),Z300⟩,⟨(R (R Z1253 u72 72) u86 86),Z4568,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2044,(R Z5338 u87 87),Z2044,Z2044⟩,⟨(R u113 Z2712 113),Z6552,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3674,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1442 90),(R (R Z4779 u8 8) u72 72),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2224 43),Z5686,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2850,Z6843,Z2850,Z2850⟩⟩,⟨⟨(R Z907 u26 26),Z3868,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u128 Z1660 128),(R (R Z4872 u8 8) u72 72),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 Z2330 45),Z5813,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3005 43),(R Z7073 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3295 128),(R Z7532 u94 94),(R u65 Z117 65)⟩,⟨(R u22 Z1100 22),Z4108,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1943,Z5044,Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6356,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3500,(R Z7735 u94 94),Z406⟩,⟨(R u90 Z1341 90),Z4620,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2072 u8 8),Z5382,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2755,(R Z6592 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u45 Z631 45),Z3722,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1471,(R (R Z4797 u8 8) u72 72),Z1471,Z1471⟩,⟨(R u107 Z2241 107),Z5713,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z2877 128),Z6913,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z984 u87 87),(R Z3918 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1755,(R (R Z4888 u8 8) u72 72),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5866,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3047,(R Z7120 u31 31),Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3111 45),Z7398,(R u1 Z12 1)⟩,⟨Z1005,(R (R Z4008 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u107 Z1819 107),Z4929,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),Z6054,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z177,(R u128 Z3315 128),(R Z7601 u94 94),Z177⟩,⟨Z1152,Z4277,Z1152,Z1152⟩,⟨Z1982,(R Z5226 u87 87),Z1982,Z1982⟩,⟨Z2653,Z6438,Z2653,Z2653⟩⟩,⟨⟨(R u90 Z501 90),Z3585,(R Z7785 u94 94),(R u90 Z501 90)⟩,⟨Z1391,Z4720,Z1391,Z1391⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5544 u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2796,Z6690,Z2796,Z2796⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z3794,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1518,(R (R Z4844 u8 8) u72 72),Z1518,Z1518⟩,⟨(R u107 Z2278 107),Z5755,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2947,Z6972,Z2947,Z2947⟩⟩⟩,⟨⟨⟨Z35,Z3158,(R Z7426 u31 31),Z35⟩,⟨Z1027,(R (R Z4028 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1862,Z4992,Z1862,Z1862⟩,⟨(R u49 Z2523 49),(R Z6136 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3382,(R Z7643 u94 94),(R u65 Z227 65)⟩,⟨Z1210,Z4512,Z1210,Z1210⟩,⟨Z2017,Z5290,Z2017,Z2017⟩,⟨Z2675,Z6478,Z2675,Z2675⟩⟩,⟨⟨(R u107 Z551 107),Z3632,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1421,(R (R Z4748 u8 8) u72 72),Z1421,Z1421⟩,⟨Z2204,Z5662,Z2204,Z2204⟩,⟨Z2830,Z6801,Z2830,Z2830⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z3843,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R Z1622 u87 87),(R (R Z4860 u8 8) u72 72),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2316 109),Z5784,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2983,(R Z7006 u94 94),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3236 u31 31) u64 64),Z7475,(R u65 Z68 65)⟩,⟨(R u22 Z1044 22),(R (R Z4046 u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1889,Z5015,Z1889,Z1889⟩,⟨(R u113 Z2556 113),(R Z6314 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z318,Z3462,(R Z7665 u31 31),Z318⟩,⟨(R Z1278 u26 26),Z4584,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2049,Z5357,Z2049,Z2049⟩,⟨(R u113 Z2719 113),(R Z6574 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z596 80),Z3684,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1447,(R (R Z4783 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u107 Z2228 107),Z5696,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2859,(R Z6851 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z936,Z3876,Z936,Z936⟩,⟨(R u128 (R u80 Z1671 80) 128),(R (R Z4876 u8 8) u72 72),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u45 Z2335 45),Z5826,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u43 Z3016 43),Z7095,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 Z3299 128),Z7568,(R u65 Z127 65)⟩,⟨(R u22 Z1104 22),Z4116,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1956,Z5048,Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z6384,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3519,Z7748,(R u65 Z449 65)⟩,⟨(R u90 Z1348 90),Z4636,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2078,Z5387,Z2078,Z2078⟩,⟨Z2771,(R Z6612 u31 31),Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3737,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1488 u31 31),(R (R (R Z4816 u8 8) u72 72) u87 87),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u43 Z2245 43),Z5718,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u128 Z2881 128),(R Z6937 u94 94),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z989,(R (R Z3976 u8 8) u72 72),Z989,Z989⟩,⟨Z1771,(R (R Z4892 u8 8) u72 72),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5871,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3067,(R Z7138 u94 94),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z3119 45),Z7406,(R u65 Z21 65)⟩,⟨Z1009,(R (R Z4012 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1833,Z4940,Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R Z6066 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z187,Z3321,(R Z7608 u31 31),Z187⟩,⟨Z1160,(R Z4392 u87 87),Z1160,Z1160⟩,⟨Z1988,Z5249,Z1988,Z1988⟩,⟨Z2662,Z6454,Z2662,Z2662⟩⟩,⟨⟨(R u90 Z505 90),Z3594,(R Z7792 u94 94),(R u90 Z505 90)⟩,⟨Z1403,(R (R Z4734 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5557 u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2805,Z6719,Z2805,Z2805⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z3800,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u22 Z1534 22),(R (R Z4848 u8 8) u72 72),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2300 45),Z5760,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2958,Z6976,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3180 u64 64),Z7432,(R u1 Z39 1)⟩,⟨Z1031,(R (R Z4032 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1874,Z4997,Z1874,Z1874⟩,⟨(R u49 Z2527 49),Z6176,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3412,Z7648,(R u65 Z237 65)⟩,⟨Z1219,Z4524,Z1219,Z1219⟩,⟨Z2022,Z5305,Z2022,Z2022⟩,⟨Z2679,Z6486,Z2679,Z2679⟩⟩,⟨⟨(R u107 Z558 107),Z3639,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1431,(R (R (R Z4770 u8 8) u72 72) u87 87),Z1431,Z1431⟩,⟨(R u43 Z2212 43),Z5668,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2838 u87 87),Z6814,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3858,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1646 u16 16) u31 31),(R (R Z4864 u8 8) u72 72),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u109 Z2322 109),Z5790,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2987 90),Z7023,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3241 128),Z7497,Z88⟩,⟨(R (R Z1090 u86 86) u87 87),(R Z4068 u87 87),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u45 Z1899 45),Z5021,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2575,Z6326,Z2575,Z2575⟩⟩,⟨⟨(R Z325 u8 8),Z3467,Z7675,(R Z325 u8 8)⟩,⟨(R u90 Z1284 90),Z4596,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2054,Z5367,Z2054,Z2054⟩,⟨Z2731,(R Z6580 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z603 80),Z3707,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u90 Z1451 90),(R (R Z4789 u8 8) u72 72),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2233 107),Z5703,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2866 u64 64),Z6886,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z959,Z3880,Z959,Z959⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z4880 u8 8) u72 72),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5852,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u107 Z3031 107),Z7103,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z141,(R u128 Z3303 128),Z7572,Z141⟩,⟨(R u22 Z1108 22),Z4208,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1965,Z5054,Z1965,Z1965⟩,⟨Z2633,Z6404,Z2633,Z2633⟩⟩,⟨⟨Z474,Z3543,Z7761,Z474⟩,⟨(R (R u90 Z1356 90) u94 94),Z4676,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2086,Z5402,Z2086,Z2086⟩,⟨Z2781,(R Z6620 u31 31),Z2781,Z2781⟩⟩,⟨⟨(R u109 Z657 109),Z3759,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1503,(R (R (R Z4820 u8 8) u72 72) u87 87),Z1503,Z1503⟩,⟨(R u43 Z2249 43),Z5722,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2885,Z6942,Z2885,Z2885⟩⟩,⟨⟨Z993,(R (R Z3986 u8 8) u72 72),Z993,Z993⟩,⟨Z1778,(R (R Z4896 u8 8) u72 72),Z1778,Z1778⟩,⟨(R Z2456 u64 64),Z5982,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3075 u64 64),(R Z7149 u31 31),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3139 109),(R Z7415 u31 31),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z4016 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1843,Z4949,Z1843,Z1843⟩,⟨(R u113 Z2513 113),Z6078,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3328,Z7614,(R Z192 u72 72)⟩,⟨(R Z1170 u31 31),(R Z4416 u87 87),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z1992,Z5262,Z1992,Z1992⟩,⟨Z2666,(R Z6462 u31 31),Z2666,Z2666⟩⟩,⟨⟨(R u43 Z525 43),Z3613,Z7821,(R u43 Z525 43)⟩,⟨Z1409,(R (R Z4740 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2177,(R Z5566 u87 87),Z2177,Z2177⟩,⟨Z2809,Z6781,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z758 80),Z3821,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1605,(R (R Z4852 u8 8) u72 72),Z1605,Z1605⟩,⟨(R u45 Z2308 45),Z5766,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2970 u26 26),(R Z6983 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3185 128),(R (R Z7453 u31 31) u94 94),(R u1 Z44 1)⟩,⟨Z1035,(R (R Z4036 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1879,Z5001,Z1879,Z1879⟩,⟨(R u49 Z2532 49),(R Z6200 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3420,(R Z7653 u94 94),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1249 u86 86) u87 87),Z4544,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2032,Z5310,Z2032,Z2032⟩,⟨(R u49 Z2688 49),(R Z6534 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z568,Z3654,Z568,Z568⟩,⟨(R Z1437 u26 26),(R (R Z4775 u8 8) u72 72),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2217 43),Z5672,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2843,Z6825,Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3862,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z4868 u8 8) u72 72),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2326 109),Z5805,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u90 Z2991 90),Z7041,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3291 128),Z7508,(R u1 Z100 1)⟩,⟨(R u22 Z1096 22),Z4088,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1925 109),Z5027,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2588 49),Z6336,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3493,(R Z7701 u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨Z1306,Z4604,Z1306,Z1306⟩,⟨Z2061,Z5372,Z2061,Z2061⟩,⟨Z2748,(R Z6586 u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u80 Z610 80),Z3713,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u90 Z1455 90),(R (R Z4793 u8 8) u72 72),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2237 107),Z5708,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z2871 128),Z6897,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z971,Z3884,Z971,Z971⟩,⟨Z1731,(R (R Z4884 u8 8) u72 72),Z1731,Z1731⟩,⟨(R u109 Z2363 109),Z5862,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u107 Z3041 107),Z7111,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z161,(R u128 Z3307 128),Z7576,Z161⟩,⟨(R u22 Z1112 22),Z4236,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1969,Z5197,Z1969,Z1969⟩,⟨Z2645,(R Z6416 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3559,(R (R Z7772 u31 31) u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1362,Z4690,Z1362,Z1362⟩,⟨(R Z2097 u72 72),Z5410,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2785 u86 86),Z6648,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u109 Z664 109),Z3763,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1507,(R (R (R Z4824 u8 8) u72 72) u87 87),Z1507,Z1507⟩,⟨(R u107 Z2269 107),Z5737,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u49 Z2908 49),Z6961,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z997,(R (R (R Z3996 u8 8) u72 72) u87 87),Z997,Z997⟩,⟨Z1782,(R (R Z4900 u8 8) u72 72),Z1782,Z1782⟩,⟨(R (R Z2460 u16 16) u64 64),Z6004,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 Z3089 128),(R Z7218 u94 94),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3102,(R Z7259 u94 94),(R u1 Z4 1)⟩,⟨Z1002,(R (R Z4005 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1807,(R Z4923 u87 87),Z1807,Z1807⟩,⟨(R u49 Z2492 49),Z6046,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z167 u8 8),(R u128 Z3312 128),(R Z7598 u94 94),(R Z167 u8 8)⟩,⟨(R u22 Z1119 22),Z4252,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1979,Z5205,Z1979,Z1979⟩,⟨Z2650,Z6428,Z2650,Z2650⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3578,(R Z7782 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1385 u31 31),Z4708,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5417,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2793,Z6676,Z2793,Z2793⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3773,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R Z1515 u94 94),(R (R Z4841 u8 8) u72 72),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2274 107),Z5748,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u113 Z2937 113),Z6966,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3150 109),Z7420,(R u65 Z30 65)⟩,⟨Z1024,(R (R Z4025 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1856,(R Z4976 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2520 113),Z6118,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3359,Z7628,(R u65 Z221 65)⟩,⟨(R u22 Z1205 22),Z4496,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2006,Z5282,Z2006,Z2006⟩,⟨Z2672,Z6472,Z2672,Z2672⟩⟩,⟨⟨(R u107 Z545 107),Z3618,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1418,(R (R Z4745 u8 8) u72 72),Z1418,Z1418⟩,⟨Z2201,Z5653,Z2201,Z2201⟩,⟨Z2819,Z6794,Z2819,Z2819⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3830,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R Z1619 u87 87),(R (R Z4857 u8 8) u72 72),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2313 109),Z5775,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2978,(R Z7003 u94 94),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3211,(R Z7459 u94 94),(R u65 Z65 65)⟩,⟨Z1040,(R (R Z4043 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1886,Z5010,Z1886,Z1886⟩,⟨(R u113 Z2553 113),Z6300,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z314,Z3437,(R Z7658 u94 94),Z314⟩,⟨Z1254,Z4572,Z1254,Z1254⟩,⟨Z2046,(R Z5339 u87 87),Z2046,Z2046⟩,⟨(R u113 Z2713 113),Z6554,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3675,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1443 90),(R (R Z4780 u8 8) u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2225 43),Z5692,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2852,Z6844,Z2852,Z2852⟩⟩,⟨⟨(R u90 Z923 90),Z3873,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R (R Z4873 u8 8) u72 72),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u45 Z2331 45),Z5815,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3009 43),Z7078,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3296 128),(R Z7535 u94 94),(R u65 Z118 65)⟩,⟨(R u22 Z1101 22),Z4112,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1946,Z5045,Z1946,Z1946⟩,⟨(R u113 Z2612 113),Z6364,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3503,(R Z7737 u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1342 90),Z4624,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2075 u8 8),Z5383,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2762,(R Z6594 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u45 Z633 45),Z3724,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1472,(R (R Z4798 u8 8) u72 72),Z1472,Z1472⟩,⟨Z2242,Z5714,Z2242,Z2242⟩,⟨Z2878,Z6933,Z2878,Z2878⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z3973 u8 8) u72 72),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1756,(R (R Z4889 u8 8) u72 72),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5867,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3052,(R Z7128 u94 94),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3113 45),Z7399,(R u1 Z18 1)⟩,⟨Z1006,(R (R Z4009 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u107 Z1827 107),Z4931,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),Z6056,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,(R u128 Z3316 128),(R Z7602 u94 94),Z181⟩,⟨Z1154,(R Z4376 u87 87),Z1154,Z1154⟩,⟨Z1985,(R Z5227 u87 87),Z1985,Z1985⟩,⟨Z2654,Z6440,Z2654,Z2654⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3586,(R Z7787 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1394,Z4724,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5548 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2797,Z6694,Z2797,Z2797⟩⟩,⟨⟨Z724,Z3795,Z724,Z724⟩,⟨(R u22 Z1521 22),(R (R Z4845 u8 8) u72 72),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨Z2294,Z5756,Z2294,Z2294⟩,⟨Z2949,(R Z6973 u94 94),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3163,Z7428,(R u1 Z36 1)⟩,⟨Z1028,(R (R Z4029 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1863,Z4993,Z1863,Z1863⟩,⟨(R u49 Z2524 49),(R Z6140 u31 31),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3384,(R Z7644 u31 31),(R u65 Z231 65)⟩,⟨(R u22 Z1212 22),Z4514,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2018,Z5299,Z2018,Z2018⟩,⟨Z2676,Z6480,Z2676,Z2676⟩⟩,⟨⟨(R u107 Z554 107),Z3633,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1422,(R (R Z4749 u8 8) u72 72),Z1422,Z1422⟩,⟨Z2205,Z5663,Z2205,Z2205⟩,⟨(R Z2835 u87 87),Z6802,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3847,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R Z1623 u87 87),(R (R Z4861 u8 8) u72 72),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2317 109),Z5785,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2984,(R Z7007 u94 94),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3237 u31 31),Z7479,(R u65 Z69 65)⟩,⟨Z1068,(R (R Z4047 u8 8) u72 72),Z1068,Z1068⟩,⟨Z1890,Z5017,Z1890,Z1890⟩,⟨(R u113 Z2557 113),(R Z6316 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3463,Z7667,Z320⟩,⟨(R Z1279 u26 26),Z4586,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2050,Z5358,Z2050,Z2050⟩,⟨(R u113 Z2720 113),(R Z6576 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z597 80),Z3688,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1448,(R (R (R Z4785 u8 8) u72 72) u87 87),Z1448,Z1448⟩,⟨(R u107 Z2229 107),Z5697,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2861 u64 64),(R Z6852 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z941,Z3877,Z941,Z941⟩,⟨Z1678,(R (R Z4877 u8 8) u72 72),Z1678,Z1678⟩,⟨(R u45 Z2337 45),Z5835,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u43 Z3018 43),(R Z7098 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 Z3300 128),(R Z7569 u94 94),(R u65 Z128 65)⟩,⟨(R u22 Z1105 22),Z4120,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1959,Z5049,Z1959,Z1959⟩,⟨(R u113 Z2617 113),Z6386,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3524,Z7754,Z455⟩,⟨(R u90 Z1353 90),Z4640,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2080,Z5392,Z2080,Z2080⟩,⟨Z2772,(R Z6614 u31 31),Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3739,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1489 u31 31),(R (R (R Z4817 u8 8) u72 72) u87 87),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u43 Z2246 43),Z5719,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2882,(R Z6938 u31 31),Z2882,Z2882⟩⟩,⟨⟨Z990,(R (R Z3982 u8 8) u72 72),Z990,Z990⟩,⟨Z1772,(R (R Z4893 u8 8) u72 72),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5872,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3072,(R Z7141 u94 94),Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3121 45),Z7411,(R u65 Z22 65)⟩,⟨Z1016,(R (R Z4013 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1837,Z4942,Z1837,Z1837⟩,⟨(R u113 Z2510 113),(R Z6068 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3324,(R Z7609 u31 31),(R Z188 u72 72)⟩,⟨Z1161,(R Z4400 u87 87),Z1161,Z1161⟩,⟨Z1989,Z5254,Z1989,Z1989⟩,⟨Z2663,Z6456,Z2663,Z2663⟩⟩,⟨⟨Z512,Z3595,Z7818,Z512⟩,⟨Z1404,(R (R Z4735 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2155,(R Z5558 u87 87),Z2155,Z2155⟩,⟨Z2806,(R Z6755 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z3801,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z4849 u8 8) u72 72),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2301 45),Z5762,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2960,Z6977,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3181 u64 64),(R Z7444 u94 94),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z4033 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1875,Z4998,Z1875,Z1875⟩,⟨(R u49 Z2529 49),Z6182,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3413,Z7649,(R u65 Z239 65)⟩,⟨(R Z1226 u8 8),Z4532,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2025,Z5307,Z2025,Z2025⟩,⟨Z2680,(R Z6498 u94 94),Z2680,Z2680⟩⟩,⟨⟨Z559,Z3641,Z559,Z559⟩,⟨Z1432,(R (R Z4772 u8 8) u72 72),Z1432,Z1432⟩,⟨(R u43 Z2213 43),Z5669,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2839 u87 87),Z6819,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3859,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1647 u31 31) u64 64),(R (R Z4865 u8 8) u72 72),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u109 Z2323 109),Z5792,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u90 Z2988 90),Z7027,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3244 128),Z7502,(R u1 Z89 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4076,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u45 Z1905 45),Z5023,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2576 49),Z6328,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z341,Z3488,Z7678,Z341⟩,⟨(R u90 Z1286 90),Z4597,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2055,Z5368,Z2055,Z2055⟩,⟨Z2734,(R Z6582 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u80 Z604 80),Z3708,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u90 Z1452 90),(R (R Z4790 u8 8) u72 72),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2234 107),Z5704,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z2868 128),Z6888,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z960,Z3881,Z960,Z960⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4881 u8 8) u72 72),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),Z5854,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3033 107),Z7105,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z149,(R u128 Z3304 128),Z7573,Z149⟩,⟨(R u22 Z1109 22),Z4212,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1966,Z5056,Z1966,Z1966⟩,⟨Z2636,Z6406,Z2636,Z2636⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3545,Z7764,(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4680,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2087,Z5405,Z2087,Z2087⟩,⟨(R Z2782 u86 86),(R Z6624 u31 31),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u109 Z659 109),Z3760,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1504,(R (R (R Z4821 u8 8) u72 72) u87 87),Z1504,Z1504⟩,⟨(R u43 Z2250 43),Z5723,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u128 Z2886 128),Z6944,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z994,(R (R Z3988 u8 8) u72 72),Z994,Z994⟩,⟨Z1779,(R (R Z4897 u8 8) u72 72),Z1779,Z1779⟩,⟨(R Z2457 u16 16),Z5984,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3077 u64 64),Z7167,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3141 109),Z7416,(R u65 Z26 65)⟩,⟨Z1020,(R (R Z4019 u8 8) u72 72),Z1020,Z1020⟩,⟨Z1847,(R Z4968 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2515 113),Z6082,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3339,Z7615,(R Z193 u72 72)⟩,⟨(R Z1172 u31 31),(R Z4420 u87 87),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z1993,Z5264,Z1993,Z1993⟩,⟨Z2667,(R Z6464 u31 31),Z2667,Z2667⟩⟩,⟨⟨(R u43 Z530 43),Z3614,Z7828,(R u43 Z530 43)⟩,⟨Z1410,(R (R Z4741 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2178,(R Z5569 u87 87),Z2178,Z2178⟩,⟨Z2810,Z6783,Z2810,Z2810⟩⟩,⟨⟨Z764,Z3823,Z764,Z764⟩,⟨Z1610,(R (R Z4853 u8 8) u72 72),Z1610,Z1610⟩,⟨(R u45 Z2309 45),Z5767,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2971 u26 26),(R Z6992 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3186 128),(R Z7455 u94 94),(R u1 Z45 1)⟩,⟨Z1036,(R (R Z4038 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1881,Z5002,Z1881,Z1881⟩,⟨(R u113 Z2549 113),(R Z6204 u31 31),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3427,(R Z7654 u94 94),(R u78 Z282 78)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z4554,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2035,(R Z5331 u87 87),Z2035,Z2035⟩,⟨(R u49 Z2694 49),(R Z6538 u31 31),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z579,Z3656,Z579,Z579⟩,⟨(R Z1439 u26 26),(R (R Z4776 u8 8) u72 72),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2221 43),Z5677,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2844,(R Z6830 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3863,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z4869 u8 8) u72 72),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2327 109),Z5806,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u90 Z2992 90),(R Z7044 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u128 Z3292 128),(R Z7522 u94 94),(R u1 Z104 1)⟩,⟨(R u22 Z1097 22),Z4092,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u109 Z1930 109),Z5033,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2591 49),Z6344,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3495,(R Z7708 u31 31),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1335 90),Z4608,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2063,Z5378,Z2063,Z2063⟩,⟨(R u22 Z2749 22),(R Z6587 u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z611,Z3715,Z611,Z611⟩,⟨Z1459,(R (R Z4794 u8 8) u72 72),Z1459,Z1459⟩,⟨(R u107 Z2238 107),Z5709,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2872,Z6904,Z2872,Z2872⟩⟩,⟨⟨Z972,Z3885,Z972,Z972⟩,⟨Z1742,(R (R Z4885 u8 8) u72 72),Z1742,Z1742⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5863,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u107 Z3042 107),Z7114,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u128 Z3308 128),(R Z7588 u94 94),(R Z162 u8 8)⟩,⟨(R u22 Z1113 22),Z4240,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1970,Z5199,Z1970,Z1970⟩,⟨Z2646,(R Z6418 u31 31),Z2646,Z2646⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3560,(R (R Z7774 u31 31) u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1381 u31 31),Z4692,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R Z2098 u72 72),Z5412,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2786 u86 86),Z6658,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3764,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1509,(R (R (R Z4825 u8 8) u72 72) u87 87),Z1509,Z1509⟩,⟨(R u107 Z2270 107),Z5739,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2921 113),(R Z6962 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z998,(R (R Z4001 u8 8) u72 72),Z998,Z998⟩,⟨Z1784,(R (R Z4901 u8 8) u72 72),Z1784,Z1784⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6012,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3090 128),(R Z7229 u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3105,(R Z7260 u94 94),(R u1 Z8 1)⟩,⟨Z1003,(R (R Z4006 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u107 Z1815 107),Z4926,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2496 49),Z6050,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z175,(R u128 Z3313 128),(R Z7599 u94 94),Z175⟩,⟨Z1149,Z4272,Z1149,Z1149⟩,⟨Z1980,Z5206,Z1980,Z1980⟩,⟨Z2651,Z6430,Z2651,Z2651⟩⟩,⟨⟨(R u78 Z498 78),Z3581,(R Z7783 u94 94),(R u78 Z498 78)⟩,⟨Z1387,Z4712,Z1387,Z1387⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5521 u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2794,Z6678,Z2794,Z2794⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3774,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R Z1516 u94 94),(R (R Z4842 u8 8) u72 72),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2276 107),Z5749,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2942,Z6967,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3151 109),Z7424,(R u65 Z32 65)⟩,⟨Z1025,(R (R Z4026 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1858,(R Z4977 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z6122,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3373,(R Z7634 u94 94),(R u65 Z225 65)⟩,⟨Z1206,Z4508,Z1206,Z1206⟩,⟨Z2009,Z5283,Z2009,Z2009⟩,⟨Z2673,Z6474,Z2673,Z2673⟩⟩,⟨⟨(R u107 Z547 107),Z3619,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1419,(R (R Z4746 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2202,Z5659,Z2202,Z2202⟩,⟨Z2821,Z6796,Z2821,Z2821⟩⟩,⟨⟨(R u80 Z809 80),Z3831,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1620 u87 87),(R (R Z4858 u8 8) u72 72),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2314 109),Z5778,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2979 90),(R Z7004 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3234 u31 31) u64 64),(R Z7464 u31 31),(R u65 Z66 65)⟩,⟨Z1041,(R (R Z4044 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1887,Z5011,Z1887,Z1887⟩,⟨(R u113 Z2554 113),Z6302,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z315,Z3439,(R Z7662 u31 31),Z315⟩,⟨(R Z1275 u26 26),Z4580,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2047,Z5352,Z2047,Z2047⟩,⟨(R u113 Z2714 113),(R (R Z6570 u31 31) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3677,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1444,(R (R Z4781 u8 8) u72 72),Z1444,Z1444⟩,⟨(R u107 Z2226 107),Z5693,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2853,(R Z6849 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u90 Z924 90),Z3874,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u80 Z1668 80),(R (R Z4874 u8 8) u72 72),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u45 Z2332 45),Z5816,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3011 43),(R Z7086 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3297 128),(R Z7537 u94 94),(R u65 Z125 65)⟩,⟨(R u22 Z1102 22),Z4113,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1949,Z5046,Z1949,Z1949⟩,⟨(R u113 Z2613 113),(R Z6366 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3505,(R Z7738 u94 94),(R u65 Z434 65)⟩,⟨(R u90 Z1343 90),Z4628,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2076,Z5384,Z2076,Z2076⟩,⟨Z2763,(R Z6604 u31 31),Z2763,Z2763⟩⟩,⟨⟨(R u45 Z634 45),Z3733,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1473,(R (R (R Z4814 u8 8) u72 72) u87 87),Z1473,Z1473⟩,⟨(R u43 Z2243 43),Z5715,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2879,Z6934,Z2879,Z2879⟩⟩,⟨⟨Z986,(R (R Z3974 u8 8) u72 72),Z986,Z986⟩,⟨Z1768,(R (R Z4890 u8 8) u72 72),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5868,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3054,(R Z7129 u31 31),Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3115 45),Z7401,(R u65 Z19 65)⟩,⟨Z1007,(R (R Z4010 u8 8) u72 72),Z1007,Z1007⟩,⟨(R u107 Z1828 107),Z4933,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),Z6058,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3317,(R Z7603 u94 94),Z182⟩,⟨Z1155,(R Z4385 u87 87),Z1155,Z1155⟩,⟨Z1986,(R Z5229 u87 87),Z1986,Z1986⟩,⟨Z2660,Z6442,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z503 78),Z3589,(R Z7788 u94 94),(R u78 Z503 78)⟩,⟨Z1395,Z4728,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5552 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2801,Z6696,Z2801,Z2801⟩⟩,⟨⟨(R Z746 u16 16),Z3797,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1523,(R (R Z4846 u8 8) u72 72),Z1523,Z1523⟩,⟨(R u45 Z2298 45),Z5757,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2952,(R Z6974 u31 31),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3176,Z7429,(R u1 Z37 1)⟩,⟨Z1029,(R (R Z4030 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1867,Z4994,Z1867,Z1867⟩,⟨(R u49 Z2525 49),Z6154,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3385,Z7646,(R u65 Z232 65)⟩,⟨(R u22 Z1214 22),Z4516,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2020,Z5303,Z2020,Z2020⟩,⟨Z2677,Z6482,Z2677,Z2677⟩⟩,⟨⟨(R u107 Z556 107),Z3635,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1423,(R (R Z4750 u8 8) u72 72),Z1423,Z1423⟩,⟨Z2206,Z5664,Z2206,Z2206⟩,⟨(R Z2836 u87 87),Z6806,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z3848,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1625,(R (R Z4862 u8 8) u72 72),Z1625,Z1625⟩,⟨(R u109 Z2320 109),Z5787,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2985 90),(R Z7012 u31 31),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3238 128),Z7483,(R u65 Z70 65)⟩,⟨Z1088,(R (R Z4048 u8 8) u72 72),Z1088,Z1088⟩,⟨(R u45 Z1892 45),Z5018,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),(R Z6320 u31 31),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3464,Z7669,(R Z323 u8 8)⟩,⟨(R u90 Z1281 90),Z4588,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2051,Z5360,Z2051,Z2051⟩,⟨(R u113 Z2725 113),(R Z6577 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z599,Z3690,Z599,Z599⟩,⟨Z1449,(R (R Z4787 u8 8) u72 72),Z1449,Z1449⟩,⟨(R u107 Z2230 107),Z5698,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2864 u64 64),(R Z6854 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z954,Z3878,Z954,Z954⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4878 u8 8) u72 72),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),Z5839,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u43 Z3019 43),(R Z7099 u31 31),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 Z3301 128),(R Z7570 u31 31),(R u65 Z130 65)⟩,⟨(R u22 Z1106 22),(R Z4200 u87 87),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1962,Z5052,Z1962,Z1962⟩,⟨Z2626,Z6394,Z2626,Z2626⟩⟩,⟨⟨Z459,Z3531,Z7755,Z459⟩,⟨(R (R u90 Z1354 90) u94 94),Z4644,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2081,Z5394,Z2081,Z2081⟩,⟨Z2774,(R Z6616 u31 31),Z2774,Z2774⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3756,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1490 u31 31),(R (R (R Z4818 u8 8) u72 72) u87 87),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u43 Z2247 43),Z5720,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z2883 128),Z6940,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z991,(R (R Z3983 u8 8) u72 72),Z991,Z991⟩,⟨Z1774,(R (R Z4894 u8 8) u72 72),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5972,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3073 u64 64),(R Z7142 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3134 109),Z7413,(R u65 Z23 65)⟩,⟨Z1017,(R (R Z4014 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1840,Z4946,Z1840,Z1840⟩,⟨(R u113 Z2511 113),(R Z6072 u31 31),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3325,(R Z7610 u31 31),(R Z189 u72 72)⟩,⟨Z1164,(R Z4404 u87 87),Z1164,Z1164⟩,⟨Z1990,Z5259,Z1990,Z1990⟩,⟨Z2664,(R Z6458 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u43 Z519 43),Z3596,Z7819,(R u43 Z519 43)⟩,⟨Z1407,(R (R (R Z4737 u8 8) u72 72) u87 87),Z1407,Z1407⟩,⟨Z2175,(R Z5563 u87 87),Z2175,Z2175⟩,⟨Z2807,Z6779,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z752 80),Z3811,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1599,(R (R Z4850 u8 8) u72 72),Z1599,Z1599⟩,⟨(R u45 Z2306 45),Z5763,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2963,Z6978,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3182 u64 64),Z7448,(R u1 Z42 1)⟩,⟨Z1033,(R (R Z4034 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1876,Z4999,Z1876,Z1876⟩,⟨(R u49 Z2530 49),Z6186,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3417,Z7650,Z244⟩,⟨Z1245,Z4536,Z1245,Z1245⟩,⟨Z2026,Z5308,Z2026,Z2026⟩,⟨Z2681,Z6510,Z2681,Z2681⟩⟩,⟨⟨Z565,Z3644,Z565,Z565⟩,⟨Z1433,(R (R Z4773 u8 8) u72 72),Z1433,Z1433⟩,⟨(R u43 Z2214 43),Z5670,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2840,(R Z6820 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3860,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R Z4866 u8 8) u72 72),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2324 109),Z5802,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2989,Z7032,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3246 128),(R Z7503 u94 94),(R u1 Z91 1)⟩,⟨(R Z1093 u86 86),Z4080,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1918 109),Z5025,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2578 49),Z6332,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z344,Z3489,Z7683,Z344⟩,⟨(R u90 Z1287 90),Z4599,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2057,Z5370,Z2057,Z2057⟩,⟨Z2736,(R Z6584 u94 94),Z2736,Z2736⟩⟩,⟨⟨(R u80 Z608 80),Z3710,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u90 Z1453 90),(R (R Z4791 u8 8) u72 72),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2235 107),Z5705,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2869,Z6889,Z2869,Z2869⟩⟩,⟨⟨Z962,Z3882,Z962,Z962⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z4882 u8 8) u72 72),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2361 109),Z5857,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3035 107),(R Z7109 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z150,(R u128 Z3305 128),Z7574,Z150⟩,⟨(R u22 Z1110 22),Z4220,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1967,(R Z5194 u87 87),Z1967,Z1967⟩,⟨Z2639,Z6410,Z2639,Z2639⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3553,(R (R Z7769 u31 31) u94 94),(R (R Z482 u14 14) u26 26)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4684,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2089,Z5407,Z2089,Z2089⟩,⟨(R Z2783 u86 86),Z6630,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u109 Z660 109),Z3761,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1505,(R (R (R Z4822 u8 8) u72 72) u87 87),Z1505,Z1505⟩,⟨(R u43 Z2251 43),Z5733,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2889,(R Z6950 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z995,(R (R (R Z3993 u8 8) u72 72) u87 87),Z995,Z995⟩,⟨Z1780,(R (R Z4898 u8 8) u72 72),Z1780,Z1780⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5994 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3078 u64 64),(R Z7206 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3143 109),Z7417,(R u65 Z27 65)⟩,⟨Z1021,(R (R Z4020 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1849,(R Z4969 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2516 113),Z6086,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3351,Z7619,Z194⟩,⟨(R Z1173 u31 31),Z4480,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1994,Z5266,Z1994,Z1994⟩,⟨Z2669,Z6466,Z2669,Z2669⟩⟩,⟨⟨(R u43 Z531 43),Z3615,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1411,(R (R Z4742 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2195,(R Z5573 u87 87),Z2195,Z2195⟩,⟨Z2815,(R Z6784 u94 94),Z2815,Z2815⟩⟩,⟨⟨Z776,Z3825,Z776,Z776⟩,⟨Z1611,(R (R Z4854 u8 8) u72 72),Z1611,Z1611⟩,⟨(R u45 Z2310 45),Z5769,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2972 u26 26),Z6997,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3195 128),(R Z7456 u94 94),(R u65 Z62 65)⟩,⟨Z1037,(R (R Z4039 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1882,Z5003,Z1882,Z1882⟩,⟨(R u113 Z2550 113),Z6218,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3432,(R Z7655 u94 94),(R u78 Z291 78)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z4556,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2038,(R Z5333 u87 87),Z2038,Z2038⟩,⟨Z2705,(R Z6540 u31 31),Z2705,Z2705⟩⟩,⟨⟨(R Z586 u16 16),Z3671,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1440 90),(R (R Z4777 u8 8) u72 72),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2222 43),Z5678,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2846,(R Z6839 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3864,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1657 80),(R (R Z4870 u8 8) u72 72),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2328 109),Z5811,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2993,Z7068,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3293 128),Z7526,(R u65 Z115 65)⟩,⟨(R u22 Z1098 22),Z4100,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u109 Z1931 109),Z5034,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),Z6350,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3496,(R (R Z7733 u31 31) u94 94),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1336 90),Z4612,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2066,Z5379,Z2066,Z2066⟩,⟨(R u22 Z2750 22),(R Z6588 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z615,Z3716,Z615,Z615⟩,⟨Z1464,(R (R Z4795 u8 8) u72 72),Z1464,Z1464⟩,⟨(R u107 Z2239 107),Z5710,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z2874 128),Z6905,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z982,Z3886,Z982,Z982⟩,⟨Z1749,(R (R Z4886 u8 8) u72 72),Z1749,Z1749⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5864,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u107 Z3044 107),Z7115,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u128 Z3309 128),(R Z7589 u31 31),(R Z164 u8 8)⟩,⟨(R u22 Z1114 22),Z4244,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1973,Z5201,Z1973,Z1973⟩,⟨Z2647,(R Z6420 u31 31),Z2647,Z2647⟩⟩,⟨⟨(R u90 Z488 90),Z3561,(R Z7776 u94 94),(R u90 Z488 90)⟩,⟨(R Z1382 u31 31),Z4696,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R Z2099 u72 72),Z5414,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2787,Z6660,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z3765,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1510,(R (R Z4838 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u107 Z2271 107),Z5743,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u113 Z2924 113),(R Z6963 u31 31),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z999,(R (R Z4002 u8 8) u72 72),Z999,Z999⟩,⟨(R u43 Z1789 43),(R (R Z4902 u8 8) u72 72),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6014,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3091 128),Z7234,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3108 45),(R Z7261 u94 94),(R u1 Z9 1)⟩,⟨Z1004,(R (R Z4007 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u107 Z1818 107),Z4928,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2499 49),Z6052,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z176,(R u128 Z3314 128),(R Z7600 u94 94),Z176⟩,⟨Z1151,Z4276,Z1151,Z1151⟩,⟨Z1981,Z5207,Z1981,Z1981⟩,⟨Z2652,Z6434,Z2652,Z2652⟩⟩,⟨⟨(R u90 Z499 90),Z3582,(R Z7784 u94 94),(R u90 Z499 90)⟩,⟨Z1388,Z4716,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5533 u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2795,Z6682,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z715 78),Z3793,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1517 u94 94),(R (R Z4843 u8 8) u72 72),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2277 107),Z5754,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2946,Z6969,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3153,(R Z7425 u94 94),(R u65 Z34 65)⟩,⟨Z1026,(R (R Z4027 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1859,Z4991,Z1859,Z1859⟩,⟨Z2522,(R Z6134 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z3375,(R Z7635 u31 31),(R u65 Z226 65)⟩,⟨Z1208,Z4510,Z1208,Z1208⟩,⟨Z2015,Z5289,Z2015,Z2015⟩,⟨Z2674,Z6476,Z2674,Z2674⟩⟩,⟨⟨(R u107 Z548 107),Z3620,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1420,(R (R Z4747 u8 8) u72 72),Z1420,Z1420⟩,⟨Z2203,Z5661,Z2203,Z2203⟩,⟨Z2827,(R Z6797 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z3842,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1621,(R (R Z4859 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u109 Z2315 109),Z5780,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2982 90),(R Z7005 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3235 u31 31) u64 64),Z7470,(R u65 Z67 65)⟩,⟨Z1042,(R (R Z4045 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1888,Z5012,Z1888,Z1888⟩,⟨(R u113 Z2555 113),Z6304,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z317,Z3460,(R Z7663 u31 31),Z317⟩,⟨(R Z1276 u26 26),Z4582,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2048,Z5353,Z2048,Z2048⟩,⟨(R u113 Z2718 113),(R (R Z6572 u31 31) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u80 Z592 80),Z3680,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1446,(R (R Z4782 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u107 Z2227 107),Z5695,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2856,(R Z6850 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R Z932 u86 86),Z3875,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R (R Z4875 u8 8) u72 72),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u45 Z2334 45),Z5820,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u43 Z3015 43),(R Z7087 u31 31),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3298 128),Z7546,(R u65 Z126 65)⟩,⟨(R u22 Z1103 22),Z4115,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1955,Z5047,Z1955,Z1955⟩,⟨(R u113 Z2614 113),(R Z6372 u31 31),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3506,(R Z7739 u94 94),(R u65 Z440 65)⟩,⟨(R u90 Z1347 90),Z4632,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2077,Z5385,Z2077,Z2077⟩,⟨Z2768,(R Z6606 u31 31),Z2768,Z2768⟩⟩,⟨⟨(R u45 Z637 45),Z3735,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1487 u31 31),(R (R (R Z4815 u8 8) u72 72) u87 87),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u43 Z2244 43),Z5716,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 Z2880 128),Z6936,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z3975 u8 8) u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1770,(R (R Z4891 u8 8) u72 72),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5870,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3056,(R (R Z7137 u31 31) u94 94),Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z3117 45),(R Z7402 u94 94),(R u65 Z20 65)⟩,⟨Z1008,(R (R Z4011 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u107 Z1830 107),Z4935,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2508 113),Z6062,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z183,Z3319,(R Z7607 u31 31),Z183⟩,⟨Z1158,(R Z4388 u87 87),Z1158,Z1158⟩,⟨Z1987,(R Z5233 u87 87),Z1987,Z1987⟩,⟨Z2661,Z6450,Z2661,Z2661⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3591,(R Z7791 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1397,Z4732,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5556 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2802,Z6718,Z2802,Z2802⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z3799,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u22 Z1528 22),(R (R Z4847 u8 8) u72 72),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2299 45),Z5759,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2957,Z6975,Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3179 u64 64),Z7430,(R u1 Z38 1)⟩,⟨Z1030,(R (R Z4031 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1870,Z4996,Z1870,Z1870⟩,⟨(R u49 Z2526 49),Z6158,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3388,Z7647,(R u65 Z233 65)⟩,⟨(R u22 Z1216 22),Z4520,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2021,Z5304,Z2021,Z2021⟩,⟨Z2678,Z6484,Z2678,Z2678⟩⟩,⟨⟨(R u107 Z557 107),Z3637,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1430,(R (R Z4768 u8 8) u72 72),Z1430,Z1430⟩,⟨(R u43 Z2210 43),Z5666,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2837 u87 87),(R Z6809 u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3854,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1636,(R (R Z4863 u8 8) u72 72),Z1636,Z1636⟩,⟨(R u109 Z2321 109),Z5788,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2986,Z7018,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3239 128),(R Z7492 u94 94),(R u65 Z71 65)⟩,⟨(R (R Z1089 u86 86) u87 87),Z4056,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨(R u45 Z1898 45),Z5019,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2574,Z6324,Z2574,Z2574⟩⟩,⟨⟨(R Z324 u8 8),Z3465,Z7674,(R Z324 u8 8)⟩,⟨(R u90 Z1283 90),Z4592,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2052,Z5363,Z2052,Z2052⟩,⟨(R u113 Z2726 113),(R Z6578 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z602 80),Z3694,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u90 Z1450 90),(R (R Z4788 u8 8) u72 72),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2232 107),Z5699,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2865 u64 64),(R Z6857 u31 31),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z958,Z3879,Z958,Z958⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z4879 u8 8) u72 72),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2357 109),Z5842,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3028 107),Z7100,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z139,(R u128 Z3302 128),Z7571,Z139⟩,⟨(R u22 Z1107 22),Z4206,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1964,Z5053,Z1964,Z1964⟩,⟨Z2628,Z6402,Z2628,Z2628⟩⟩,⟨⟨Z463,Z3536,Z7759,Z463⟩,⟨(R (R u90 Z1355 90) u94 94),Z4648,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2083,Z5399,Z2083,Z2083⟩,⟨Z2777,(R Z6618 u31 31),Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3758,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1492 u31 31),(R (R (R Z4819 u8 8) u72 72) u87 87),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u43 Z2248 43),Z5721,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u128 Z2884 128),Z6941,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z992,(R (R Z3984 u8 8) u72 72),Z992,Z992⟩,⟨Z1775,(R (R Z4895 u8 8) u72 72),Z1775,Z1775⟩,⟨Z2435,Z5978,Z2435,Z2435⟩,⟨(R Z3074 u64 64),(R Z7143 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3137 109),(R Z7414 u94 94),(R u65 Z24 65)⟩,⟨Z1018,(R (R Z4015 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1841,Z4947,Z1841,Z1841⟩,⟨(R u113 Z2512 113),Z6074,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3326,Z7612,(R Z190 u72 72)⟩,⟨Z1167,(R Z4412 u87 87),Z1167,Z1167⟩,⟨Z1991,Z5260,Z1991,Z1991⟩,⟨Z2665,(R Z6460 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u43 Z522 43),Z3599,Z7820,(R u43 Z522 43)⟩,⟨Z1408,(R (R Z4739 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2176,(R Z5564 u87 87),Z2176,Z2176⟩,⟨Z2808,Z6780,Z2808,Z2808⟩⟩,⟨⟨(R u80 Z755 80),Z3818,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1602,(R (R Z4851 u8 8) u72 72),Z1602,Z1602⟩,⟨(R u45 Z2307 45),Z5764,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2968 u26 26),Z6980,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3184 u64 64),Z7449,(R u1 Z43 1)⟩,⟨Z1034,(R (R Z4035 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1878,Z5000,Z1878,Z1878⟩,⟨(R u49 Z2531 49),(R Z6198 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3418,(R (R Z7652 u31 31) u94 94),Z247⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z4540,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2029,Z5309,Z2029,Z2029⟩,⟨(R u49 Z2682 49),Z6518,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z567,Z3653,Z567,Z567⟩,⟨(R Z1435 u26 26),(R (R Z4774 u8 8) u72 72),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2216 43),Z5671,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2841,Z6824,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3861,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R Z4867 u8 8) u72 72),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2325 109),Z5804,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2990 90),Z7040,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3263,Z7507,(R u1 Z92 1)⟩,⟨(R Z1094 u87 87),Z4086,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1924 109),Z5026,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),Z6334,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3491,(R Z7699 u94 94),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1290 90),Z4600,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2060,Z5371,Z2060,Z2060⟩,⟨(R u22 Z2743 22),(R Z6585 u94 94),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u80 Z609 80),Z3712,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u90 Z1454 90),(R (R Z4792 u8 8) u72 72),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2236 107),Z5707,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2870,(R Z6892 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z970,Z3883,Z970,Z970⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z4883 u8 8) u72 72),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5859,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u107 Z3037 107),(R Z7110 u31 31),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z156,(R u128 Z3306 128),Z7575,Z156⟩,⟨(R u22 Z1111 22),Z4232,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1968,Z5196,Z1968,Z1968⟩,⟨Z2642,(R Z6414 u94 94),Z2642,Z2642⟩⟩,⟨⟨(R Z483 u26 26),Z3555,(R (R Z7771 u31 31) u94 94),(R Z483 u26 26)⟩,⟨Z1360,Z4688,Z1360,Z1360⟩,⟨Z2092,Z5409,Z2092,Z2092⟩,⟨(R Z2784 u86 86),Z6638,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u109 Z663 109),Z3762,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1506,(R (R (R Z4823 u8 8) u72 72) u87 87),Z1506,Z1506⟩,⟨(R u43 Z2252 43),Z5734,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u49 Z2902 49),Z6959,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z996,(R (R (R Z3995 u8 8) u72 72) u87 87),Z996,Z996⟩,⟨Z1781,(R (R Z4899 u8 8) u72 72),Z1781,Z1781⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6000 u31 31),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3079 128),Z7215,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3145 109),Z7418,(R u65 Z28 65)⟩,⟨Z1022,(R (R Z4023 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1850,(R Z4971 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2517 113),Z6088,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3352,Z7623,(R u1 Z195 1)⟩,⟨Z1201,Z4484,Z1201,Z1201⟩,⟨Z1995,Z5279,Z1995,Z1995⟩,⟨Z2670,Z6468,Z2670,Z2670⟩⟩,⟨⟨Z533,Z3616,Z533,Z533⟩,⟨Z1412,(R (R Z4743 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2196,(R Z5576 u87 87),Z2196,Z2196⟩,⟨Z2816,Z6788,Z2816,Z2816⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z3826,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1614,(R (R Z4855 u8 8) u72 72),Z1614,Z1614⟩,⟨(R u45 Z2311 45),Z5771,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2973,(R (R Z7001 u31 31) u94 94),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3198 128),(R Z7457 u94 94),(R u65 Z63 65)⟩,⟨Z1038,(R (R Z4040 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1884,Z5006,Z1884,Z1884⟩,⟨(R u113 Z2551 113),Z6296,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3433,(R Z7656 u94 94),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R Z1252 u72 72) u87 87),Z4560,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2043,(R Z5336 u87 87),Z2043,Z2043⟩,⟨(R u113 Z2708 113),Z6542,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3672,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1441 90),(R (R Z4778 u8 8) u72 72),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2223 43),Z5685,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2847,Z6841,Z2847,Z2847⟩⟩,⟨⟨Z883,Z3866,Z883,Z883⟩,⟨(R u80 Z1659 80),(R (R Z4871 u8 8) u72 72),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨Z2329,Z5812,Z2329,Z2329⟩,⟨Z2999,Z7069,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3294 128),Z7527,(R u65 Z116 65)⟩,⟨(R u22 Z1099 22),Z4104,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1939,Z5042,Z1939,Z1939⟩,⟨(R u113 Z2603 113),Z6354,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3498,(R Z7734 u94 94),(R Z352 u87 87)⟩,⟨(R u90 Z1337 90),Z4616,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2071 u8 8),Z5381,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨(R u22 Z2754 22),(R Z6590 u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z618,Z3719,Z618,Z618⟩,⟨Z1466,(R (R Z4796 u8 8) u72 72),Z1466,Z1466⟩,⟨(R u107 Z2240 107),Z5711,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z2875 128),(R Z6908 u94 94),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z3895 u8 8) u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1754,(R (R Z4887 u8 8) u72 72),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5865,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u107 Z3045 107),Z7116,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z165,(R u128 Z3310 128),Z7593,Z165⟩,⟨(R u22 Z1115 22),Z4246,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1975,Z5203,Z1975,Z1975⟩,⟨Z2648,Z6422,Z2648,Z2648⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3572,(R Z7777 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1383 u31 31),Z4700,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R Z2100 u72 72),Z5415,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2790,Z6662,Z2790,Z2790⟩⟩,⟨⟨(R u78 Z702 78),Z3767,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1513 u94 94),(R (R Z4839 u8 8) u72 72),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2272 107),Z5744,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2928 113),Z6964,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1000,(R (R Z4003 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u43 Z1801 43),(R (R Z4903 u8 8) u72 72),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2490 49),Z6042,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3096 128),(R Z7248 u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41221 ok41221)
