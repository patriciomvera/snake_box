import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s36730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523735103) (lf 8781713109969049321492) (lf 57349)) (node (lf 303139) (lf 139648916504640) (lf 8781713131959281877052) (lf 303139)) (node (lf 35738222026805) (lf 837769592691966006) (lf 35738222026805) (lf 35738222026805)) (node (lf 761883) (lf 882793497022201864) (lf 761883) (lf 761883))) (node (node (lf 9740205143287027277828) (lf 3244315) (lf 1098986071956291652) (lf 9740205143287027277828)) (node (lf 33538393350187) (lf 79171280175120) (lf 33538393350187) (lf 33538393350187)) (node (lf 125907840344261) (lf 1144027563506122816) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 846758097832804364) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175837705) (lf 3424585) (lf 8707655927592038826022) (lf 26939175837705)) (node (lf 1369155863667154988) (lf 1080947480969609240) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 8707854109071898132676) (lf 1144030862041382996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 1098976173398310924) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10330573028832560971784) (lf 3359103) (lf 8707746005082144538672) (lf 10330573028832560971784)) (node (lf 93696104730989123407855638) (lf 954857684640202796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 1062972118612672548) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 6272631656766815633428) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1335431) (lf 8523817025) (lf 792724804620124198) (lf 1335431)) (node (lf 15369347237) (lf 131954482479200) (lf 15369347237) (lf 15369347237)) (node (lf 12685107373) (lf 1080963974449463350) (lf 12685107373) (lf 12685107373)) (node (lf 2056403) (lf 6789167505832317108232) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 3309863) (lf 7674611236765148987428) (lf 1138699)) (node (lf 59927477723173) (lf 8855364976076177129488) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165191) (lf 7600977402648716738632) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 114359947362316) (lf 7449944167) (lf 7449944167))) (node (node (lf 936845490254913678) (lf 3424599) (lf 792726999885283370) (lf 936845490254913678)) (node (lf 63225610018867) (lf 6863008537417445982238) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912858267791) (lf 950373879711924232) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 1062957271447273484) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7969822190145161576584) (lf 89620801388574) (lf 7010609522600271380530) (lf 7969822190145161576584)) (node (lf 1515577) (lf 94566322274348) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 1004400585250062384) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 6494019607249497178132) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 828759099197292592) (lf 2483200005)) (node (lf 11879637157) (lf 684626314640162832) (lf 11879637157) (lf 11879637157)) (node (lf 140200551866551) (lf 927843786141843514) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 8781451894593591590920) (lf 794719) (lf 794719))) (node (node (lf 9887797121270329483274) (lf 3424565) (lf 8707664933691781955620) (lf 9887797121270329483274)) (node (lf 1062952877965025444) (lf 774702703086764056) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912455598217) (lf 9372062992111659581512) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 1098968476816801804) (lf 1925227) (lf 1925227))) (node (node (lf 46732801122309) (lf 3260771) (lf 8707709972986590625834) (lf 46732801122309)) (node (lf 33538930286643) (lf 927828391100006430) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535523123217) (lf 134154579509260) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946225) (lf 6272631653468280750094) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12684845205) (lf 10939531316) (lf 9003074055346641010738) (lf 12684845205)) (node (lf 136351858475160) (lf 109955995140148) (lf 136351858475160) (lf 136351858475160)) (node (lf 1777875) (lf 1098994320709419076) (lf 1777875) (lf 1777875)) (node (lf 8121131113) (lf 9002803822876323872788) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 855785095008075832) (lf 11208302727)) (node (lf 1400875) (lf 819734300642934800) (lf 1400875) (lf 1400875)) (node (lf 4362575929) (lf 1080973869248479296) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 8781587002582412951560) (lf 1892581) (lf 1892581))) (node (node (lf 113810124972175) (lf 3244351) (lf 9002866882067200196644) (lf 113810124972175)) (node (lf 16040419471) (lf 837753100017549336) (lf 16040419471) (lf 16040419471)) (node (lf 8634004080183119200394) (lf 113258019946574) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 1098971775351734284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268893319) (lf 3285391) (lf 6936804530807277813808) (lf 10268893319)) (node (lf 33538661720085) (lf 94564442865708) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858317001) (lf 122606956314666) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107185) (lf 7674692289463813898254) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86441664369572064459407374) (lf 107214866972730) (lf 8781713129760258621496) (lf 86441664369572064459407374)) (node (lf 138001394393267) (lf 112158508154932) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288981) (lf 6493893499862860808200) (lf 6510288981) (lf 6510288981)) (node (lf 8523833403) (lf 7010609506107596963860) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 155655) (lf 140204310388927) (lf 792723705108496420) (lf 155655)) (node (lf 1351843) (lf 109964250021960) (lf 9002947961154144174142) (lf 1351843)) (node (lf 68723570860085) (lf 100062001102902) (lf 68723570860085) (lf 68723570860085)) (node (lf 614427) (lf 1098966279136378888) (lf 614427) (lf 614427))) (node (node (lf 10268778631) (lf 3473695) (lf 134151156957288) (lf 10268778631)) (node (lf 24741897609229) (lf 1143993478645547024) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172896167502018) (lf 116556554731584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 81370839941132) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389073414974177288) (lf 3359055) (lf 7010609516003201613862) (lf 10035389073414974177288)) (node (lf 11216124835161333661712) (lf 1143997876692549656) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1062970472097464516) (lf 136347764326496) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 101162049536012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462601) (lf 79168327147536) (lf 9002947953457562779696) (lf 101715094462601)) (node (lf 105015777091751) (lf 94566322012204) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 950356289807319082) (lf 1990867) (lf 1990867)) (node (lf 68727597867061) (lf 6936714443421567451156) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1597579) (lf 8389599345) (lf 792727003643379754) (lf 1597579)) (node (lf 1324087979878400006) (lf 13087244384) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 35738356244511) (lf 918836583665762362) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 6567833598545164107784) (lf 2056347) (lf 2056347))) (node (node (lf 10403045515) (lf 3244331) (lf 6567833613938326896676) (lf 10403045515)) (node (lf 130304007577771) (lf 1080943082923098128) (lf 130304007577771) (lf 130304007577771)) (node (lf 40136939708425) (lf 918844283468480584) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 134151156957196) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3391835) (lf 7231925411090868355114) (lf 10134659219)) (node (lf 92487031319406406334308386) (lf 837756400431480862) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092566125297862) (lf 116009482878988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 134148204068876) (lf 16175194319) (lf 16175194319))) (node (node (lf 3959676955) (lf 89620801880094) (lf 7674701316454277955634) (lf 3959676955)) (node (lf 35737953558553) (lf 1116987273910353964) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 1004410480854859824) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113039213253971786519593014) (lf 7674611227969055965204) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 936845490254381104) (lf 11074084997)) (node (lf 11879637129) (lf 9371630615761105649680) (lf 11879637129) (lf 11879637129)) (node (lf 12819292319) (lf 9371900854828492554298) (lf 12819292319) (lf 12819292319)) (node (lf 1827023) (lf 8707691939896383438856) (lf 1827023) (lf 1827023))) (node (node (lf 43432789811215) (lf 3408183) (lf 7674674287159932289060) (lf 43432789811215)) (node (lf 16040468651) (lf 83567179104280) (lf 16040468651) (lf 16040468651)) (node (lf 936859236700815496) (lf 954875277631717452) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 846767993437601804) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 3211625) (lf 8707800044979138199594) (lf 14295408787)) (node (lf 33538661834789) (lf 954849990743326750) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395977) (lf 1004406080526581774) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210993) (lf 7010510423617259749390) (lf 7584210993) (lf 7584210993))) (node (node (lf 14832607381) (lf 139651063988276) (lf 8707709980683172020280) (lf 14832607381)) (node (lf 33539064487979) (lf 6442975284) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 639585914816921608) (lf 1777815) (lf 1777815)) (node (lf 136905775554745) (lf 7231925398996240449556) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13355835527) (lf 3293455) (lf 1098979474886524984) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 1080943082922737680) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 565315) (lf 927853678659469376) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 738668406630367244) (lf 1925351) (lf 1925351))) (node (node (lf 13892706443) (lf 3440961) (lf 8781587017975575740452) (lf 13892706443)) (node (lf 16040583311) (lf 83569326686232) (lf 16040583311) (lf 16040583311)) (node (lf 44535388872717) (lf 9372026966613175435342) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 855780690384781324) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671546503) (lf 3195253) (lf 8781478938181588418608) (lf 10671546503)) (node (lf 93089501971846011145191444) (lf 1144008871808237612) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912858284177) (lf 122609506451536) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507124990128) (lf 765699907515662356) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 105014166282391) (lf 116559171977280) (lf 855787290273235004) (lf 105014166282391)) (node (lf 105015911276699) (lf 1080980466318344244) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120967257) (lf 6272559592575707807752) (lf 8120967257) (lf 8120967257)) (node (lf 17114816699) (lf 8707709960891962720276) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148553160883421374) (lf 855774099891798052) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 113262784675918) (lf 1062957271447568452) (lf 1351717)) (node (lf 68723839311917) (lf 1144014369366474806) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810643) (lf 9002749773083725561864) (lf 1810643) (lf 1810643))) (node (node (lf 9731907717) (lf 3227941) (lf 7674593222366639472676) (lf 9731907717)) (node (lf 59926403964941) (lf 8855337954478412857360) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670172895966150788) (lf 8322285632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 91270202834956) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059465) (lf 3293521) (lf 8707745999584586399782) (lf 114908697059465)) (node (lf 1450129) (lf 9150359766565317345310) (lf 1450129) (lf 1450129)) (node (lf 61028331806735) (lf 9372063014101892137072) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856897103) (lf 882808885621522444) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 119307280490633) (lf 107212048400400) (lf 8781713125362212110384) (lf 119307280490633)) (node (lf 105015642742935) (lf 918828888426643500) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632900) (lf 950362886877184042) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187076642734132) (lf 738671709728833556) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1089541) (lf 8389533761) (lf 855777398426681386) (lf 1089541)) (node (lf 10847144912192639614982) (lf 131952335093872) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 69823350956063) (lf 1080966172667019322) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 7674638242969750470664) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624500363) (lf 3211569) (lf 7674638258362913259556) (lf 13624500363)) (node (lf 103915728511141) (lf 9150666003643397701648) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 9371873840927309676616) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 801730896981164044) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013756563) (lf 3440993) (lf 6936804527508742930474) (lf 12013756563)) (node (lf 102816619585683) (lf 1080950779504230430) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 116010288283660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 6567707501054132387854) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269899) (lf 94568939257900) (lf 882803390479368242) (lf 1269899)) (node (lf 66524816023605) (lf 918834384642424884) (lf 66524816023605) (lf 66524816023605)) (node (lf 974937) (lf 950373882530496562) (lf 974937) (lf 974937)) (node (lf 16712130743) (lf 6567833605142233874452) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 1098975076840013872) (lf 13221798021)) (node (lf 12416491657) (lf 7526983229984559317008) (lf 12416491657) (lf 12416491657)) (node (lf 1144019321196298398) (lf 1144016568389992506) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 843877) (lf 8707709954294892953608) (lf 843877) (lf 843877))) (node (node (lf 9961593089371192508422) (lf 3359035) (lf 7010609514903689986084) (lf 9961593089371192508422)) (node (lf 12819243151) (lf 1080947480969248792) (lf 12819243151) (lf 12819243151)) (node (lf 1663051) (lf 1117004865827766348) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 792726996127137804) (lf 16846282987) (lf 16846282987))) (node (node (lf 954846693886673028) (lf 3178861) (lf 6936777509209513541680) (lf 954846693886673028)) (node (lf 64324987412517) (lf 1080950780309930014) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 1004399483859370004) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695729) (lf 801718805977251854) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 120958896832666) (lf 100066497888310) (lf 7674728341350577111096) (lf 120958896832666)) (node (lf 94905178124558541550665754) (lf 139646432968756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827015) (lf 792708304429219848) (lf 1827015) (lf 1827015)) (node (lf 1121531563521802424) (lf 9002812830075578630164) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1122313) (lf 3195157) (lf 103364831281212) (lf 1122313)) (node (lf 15772000427) (lf 819734303461523472) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 1117004865827602496) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 936826793187459084) (lf 1990891) (lf 1990891))) (node (node (lf 7600770206283894702214) (lf 3178821) (lf 9003074047650059616292) (lf 7600770206283894702214)) (node (lf 1071961176731369614) (lf 1143997876692058136) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100344237589254090412032012) (lf 1080980466318442580) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623227781164) (lf 1062946276330831884) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1253401) (lf 3277175) (lf 7674692308155511570480) (lf 1253401)) (node (lf 1499191) (lf 819749698503360556) (lf 1499191) (lf 1499191)) (node (lf 132505178579089) (lf 950356289404665892) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506990543024) (lf 846764700808478740) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 8191210140627843104918) (lf 131952334995520) (lf 8707746011679214305340) (lf 8191210140627843104918)) (node (lf 138001260109995) (lf 136347495694388) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 8707529810309797806088) (lf 14564368585) (lf 14564368585)) (node (lf 8389615677) (lf 9002866873271107174420) (lf 8389615677) (lf 8389615677))))) (node (node (node (node (lf 1335429) (lf 8523849825) (lf 1062939682751217700) (lf 1335429)) (node (lf 10773348923200854310916) (lf 116561319559252) (lf 8781713142954398154832) (lf 10773348923200854310916)) (node (lf 11658900736126696767540) (lf 1080963973644025910) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1827019) (lf 7674593206973476683784) (lf 1827019) (lf 1827019))) (node (node (lf 110511187435657) (lf 3162407) (lf 6789167521225479897124) (lf 110511187435657)) (node (lf 33538393350157) (lf 918813495263854608) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893181639) (lf 1144046255204073536) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 101165807632396) (lf 16443547845) (lf 16443547845))) (node (node (lf 114909770817673) (lf 3473749) (lf 6789194546121779052586) (lf 114909770817673)) (node (lf 16174686381) (lf 954849988058710046) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929432590) (lf 1004384089891045384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 1071960072789655564) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6789122479188201341064) (lf 107212585041944) (lf 7674674294856513683506) (lf 6789122479188201341064)) (node (lf 9076653869361651925142) (lf 954857685445673004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 116009886089258) (lf 119311307415701) (lf 119311307415701)) (node (lf 136355885498580) (lf 6936723450620822208532) (lf 136355885498580) (lf 136355885498580)))) (node (node (node (lf 4630585349) (lf 8120967233) (lf 1062942981286101034) (lf 4630585349)) (node (lf 12282290311) (lf 1144050657881211000) (lf 12282290311) (lf 12282290311)) (node (lf 69823216672799) (lf 900822188377571386) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369933) (lf 7231925392399170682888) (lf 8389369933) (lf 8389369933))) (node (node (lf 42334217707533) (lf 3195187) (lf 6789203550022498926628) (lf 42334217707533)) (node (lf 846773498580123812) (lf 1143993478646038544) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99135754527527676485861384) (lf 1144024264971386952) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960349040712) (lf 882795691481792524) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46730922074131) (lf 3539297) (lf 9002839863767970807850) (lf 46730922074131)) (node (lf 1089973376620322978) (lf 8855337962174994251806) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62127843434573) (lf 116011093688332) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 765699907113009166) (lf 1974385) (lf 1974385))) (node (node (lf 12550660251) (lf 918828892922937388) (lf 9002947954557074407474) (lf 12550660251)) (node (lf 12416639129) (lf 102258876825652) (lf 12416639129) (lf 12416639129)) (node (lf 974919) (lf 122608163815484) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 7674638249566820237332) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 936846589766008882) (lf 2617319431)) (node (lf 96768164659336) (lf 774698304234946576) (lf 96768164659336) (lf 96768164659336)) (node (lf 35738356228145) (lf 1144016568390221882) (lf 35738356228145) (lf 35738356228145)) (node (lf 942183) (lf 8707718961494147710984) (lf 942183) (lf 942183))) (node (node (lf 87420906365063) (lf 3178813) (lf 8707709969688055742500) (lf 87420906365063)) (node (lf 11476983951) (lf 819738701508034584) (lf 11476983951) (lf 11476983951)) (node (lf 15772262603) (lf 1117004866096398412) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 882798990016725004) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691192343) (lf 3342701) (lf 801737497674924080) (lf 3691192343)) (node (lf 64325524332597) (lf 837764092583641132) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843385361) (lf 1062965520469164052) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584161841) (lf 7674674275065304383502) (lf 7584161841) (lf 7584161841))) (node (node (lf 10551960965571011592206) (lf 102265520914490) (lf 8781587028970692018232) (lf 10551960965571011592206)) (node (lf 105016045559963) (lf 954875276826345524) (lf 105016045559963) (lf 105016045559963)) (node (lf 1630359) (lf 855758700151930888) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 7674674278363839266836) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9739988966106397196292) (lf 3408153) (lf 1071961175657136190) (lf 9739988966106397196292)) (node (lf 15771984011) (lf 900799095143661584) (lf 15771984011) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 113256140750912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 765693303332175884) (lf 1597603) (lf 1597603))) (node (node (lf 44531361898509) (lf 3293509) (lf 8707628905994274553894) (lf 44531361898509)) (node (lf 62126769446957) (lf 918817893310365720) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871749) (lf 9150666041026793046100) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 882803388063301644) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330573011789929414664) (lf 3391869) (lf 9002857881465015205936) (lf 10330573011789929414664)) (node (lf 65425170178103) (lf 837764097012875308) (lf 65425170178103) (lf 65425170178103)) (node (lf 8855378520966094717072) (lf 1004407181514620964) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577896691) (lf 87970863185940) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805829785) (lf 8322023459) (lf 8707800054874742849596) (lf 10805829785)) (node (lf 9224227824150619963546) (lf 131949717749812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 801728703729385480) (lf 14564270233) (lf 14564270233)) (node (lf 8389369917) (lf 8707800032884510294036) (lf 8389369917) (lf 8389369917)))))) (node (node (node (node (node (lf 90117) (lf 115457101795695841518534718) (lf 9003074038853966594068) (lf 90117)) (node (lf 319523) (lf 139651063988288) (lf 9003074060844199149628) (lf 319523)) (node (lf 35738222026797) (lf 837769594571014198) (lf 35738222026797) (lf 35738222026797)) (node (lf 680011) (lf 936836692550746120) (lf 680011) (lf 680011))) (node (node (lf 84122371432583) (lf 3359007) (lf 1062963872007028816) (lf 84122371432583)) (node (lf 26941055131661) (lf 1080943082922835984) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111478853765) (lf 116554675683392) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 855765297221763084) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361882121) (lf 3375437) (lf 8707664934791293583398) (lf 44531361882121)) (node (lf 1369155862660481040) (lf 83571205996568) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 990906280989769924) (lf 1117024657037197408) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080994218402152620) (lf 846777889042399244) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 88520954929301) (lf 3383707) (lf 936845486496284720) (lf 88520954929301)) (node (lf 93696104730989123407757334) (lf 94564442964012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 696403) (lf 950352991003951142) (lf 696403) (lf 696403)) (node (lf 9224480056519836713138) (lf 6493992585651732906004) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597575) (lf 8523751521) (lf 846768000148668454) (lf 1597575)) (node (lf 15369281669) (lf 136350381572192) (lf 15369281669) (lf 15369281669)) (node (lf 12685099180) (lf 1116992771468492854) (lf 12685099180) (lf 12685099180)) (node (lf 1728667) (lf 6936741458422261956616) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3326247) (lf 765702103586127908) (lf 1006739467)) (node (lf 59926403915789) (lf 927820696397660176) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503777927) (lf 918844281589432392) (lf 15503777927) (lf 15503777927)) (node (lf 7986815079) (lf 10738270220) (lf 7986815079) (lf 7986815079))) (node (node (lf 936845490254913672) (lf 3473751) (lf 8707655929791062081578) (lf 936845490254913672)) (node (lf 63225878454323) (lf 819741997895434270) (lf 63225878454323) (lf 63225878454323)) (node (lf 131405666967695) (lf 1004417075240370184) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 114356189265932) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822190145161560200) (lf 107212987432990) (lf 846774593460338738) (lf 7969822190145161560200)) (node (lf 35737953558581) (lf 1144008871808598060) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406084) (lf 950362887279837232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 6567806583544469602324) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 846773497706807344) (lf 4630683653)) (node (lf 12416508069) (lf 8855121781696298680336) (lf 12416508069) (lf 12416508069)) (node (lf 12819325087) (lf 9371873833230728282170) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 9002812823478508863496) (lf 778319) (lf 778319))) (node (node (lf 9887797121270128132100) (lf 3506485) (lf 9002812838871671652388) (lf 9887797121270128132100)) (node (lf 11879669927) (lf 774702705234247704) (lf 11879669927) (lf 11879669927)) (node (lf 119310502109321) (lf 1144024264971616328) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 765703198936973324) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182836929063844724740) (lf 3309923) (lf 8781496949281563050026) (lf 10182836929063844724740)) (node (lf 31339638579237) (lf 8855364983772758523934) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192783) (lf 122606285078542) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211049) (lf 6936714440123032567822) (lf 7584211049) (lf 7584211049))) (node (node (lf 12684894357) (lf 13087014964) (lf 7231970454783723536440) (lf 12684894357)) (node (lf 1531963) (lf 112155286831156) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 122609505992784) (lf 1827033) (lf 1827033)) (node (lf 8121131065) (lf 6789203541226405904404) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13355786375) (lf 3293453) (lf 882806692772347960) (lf 13355786375)) (node (lf 10994520700901422022666) (lf 837748699420852240) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 4362575921) (lf 1117002666804314176) (lf 4362575921) (lf 4362575921)) (node (lf 1925349) (lf 9002947931467330224136) (lf 1925349) (lf 1925349))) (node (node (lf 13892722831) (lf 3350935) (lf 7674728330355460833316) (lf 13892722831)) (node (lf 12819161231) (lf 837753101896597528) (lf 12819161231) (lf 12819161231)) (node (lf 1679437) (lf 1144027563506270286) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 801737494051029004) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12282175639) (lf 3342703) (lf 7231952435987167510576) (lf 12282175639)) (node (lf 64325524299813) (lf 1080958476085526572) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178595533) (lf 116011228725310) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507191877809) (lf 846754802251038734) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88521357615247) (lf 109964249595968) (lf 9003074058645175894072) (lf 88521357615247)) (node (lf 103916399583387) (lf 113256140750900) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 6936615357632695353352) (lf 5973385289) (lf 5973385289)) (node (lf 8255266875) (lf 7231970434992514236436) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 548871) (lf 1148555360443678942) (lf 801730904363253796) (lf 548871)) (node (lf 1368227) (lf 112163273048140) (lf 1062953972912685118) (lf 1368227)) (node (lf 68723570860077) (lf 1080963973643763766) (lf 68723570860077) (lf 68723570860077)) (node (lf 1007643) (lf 6567779555349635563528) (lf 1007643) (lf 1007643))) (node (node (lf 110511187370119) (lf 3490079) (lf 1099008062188847212) (lf 110511187370119)) (node (lf 59926403964965) (lf 7527172381168909221904) (lf 59926403964965) (lf 59926403964965)) (node (lf 7822338331541218279556) (lf 1144030862041055296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 1062930883167813644) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605750792) (lf 3408207) (lf 7231970444888118886438) (lf 10035389090457605750792)) (node (lf 1450157) (lf 774706000816341022) (lf 1450157) (lf 1450157)) (node (lf 1062970472298815684) (lf 1144050653250650208) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1080994217999302828) (lf 1062950674377408524) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 88520954912905) (lf 89619861864464) (lf 1062946276331290672) (lf 88520954912905)) (node (lf 105015777091735) (lf 1144008871808335916) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 1004399485335765034) (lf 1728659) (lf 1728659)) (node (lf 66528305913909) (lf 7010501419716539875348) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1335443) (lf 8389599329) (lf 801734202898137130) (lf 1335443)) (node (lf 1324114369164140578) (lf 139648916504672) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 69823350956091) (lf 927843783054721082) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956932425629850) (lf 6789194527430081380360) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476787339) (lf 3260715) (lf 6789194542823244169252) (lf 11476787339)) (node (lf 103915460059301) (lf 1116971880478933008) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120453641) (lf 927851480844189768) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 747687700647411724) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403094675) (lf 3318163) (lf 801734199140040746) (lf 10403094675)) (node (lf 92487031301390908245950482) (lf 9371783745845017919518) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191291231262545068174) (lf 122606552645644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 1099008059235991564) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10404224882845061103626) (lf 107212987924510) (lf 8707718984583891894322) (lf 10404224882845061103626)) (node (lf 66524816023607) (lf 9372062976718496792620) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 1062972119417978928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130803) (lf 765693307493105684) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 96767761514544) (lf 13221568645)) (node (lf 12416508041) (lf 6715326490739862650896) (lf 12416508041) (lf 12416508041)) (node (lf 17114325175) (lf 1080966172667281466) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 7010609499510527197192) (lf 2089183) (lf 2089183))) (node (node (lf 43432789794827) (lf 3424567) (lf 828752498369429540) (lf 43432789794827)) (node (lf 12819243175) (lf 900803493190074392) (lf 12819243175) (lf 12819243175)) (node (lf 972888033719779464) (lf 9150539935839179931724) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846266603) (lf 855775192826560524) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876933) (lf 3228009) (lf 1062942977796407338) (lf 10268876933)) (node (lf 33538661834773) (lf 1080950779504492574) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843418185) (lf 1004410478573158414) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 6789167509130851991566) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 103364831690900) (lf 100066497396790) (lf 8781496956978144444472) (lf 103364831690900)) (node (lf 34638576115755) (lf 131948912050228) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 666607512983797768) (lf 1728711) (lf 1728711)) (node (lf 136905641107641) (lf 7674647256766074994708) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 11208417415) (lf 3457297) (lf 855787294031331388) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 1116971880478572560) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1614019) (lf 954875276826345536) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 801718802353078284) (lf 1990887) (lf 1990887))) (node (node (lf 10671480967) (lf 3473729) (lf 9002947946860493013028) (lf 10671480967)) (node (lf 855780697633505422) (lf 1080947480969347096) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 59928820162573) (lf 1117005965608026190) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630956) (lf 882802288551657484) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12282224791) (lf 3228021) (lf 9002839867066505691184) (lf 12282224791)) (node (lf 93091568025198314593337380) (lf 819749694476828716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178595473) (lf 1004393987374891044) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919390896) (lf 792721505279934484) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 105014166282383) (lf 116561319460928) (lf 8707718990081450033212) (lf 105014166282383)) (node (lf 105015911211163) (lf 1117009263874179124) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 6493920521460625080328) (lf 6510288921) (lf 6510288921)) (node (lf 16846315707) (lf 9002857866071852417044) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 882795697656070180) (lf 1106053)) (node (lf 55528894341157) (lf 113260637421646) (lf 1062963868517335120) (lf 55528894341157)) (node (lf 68723570810925) (lf 9371873831031705026614) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810635) (lf 6494001586253917896712) (lf 1810635) (lf 1810635))) (node (node (lf 10268778629) (lf 3260709) (lf 9002758795676143108132) (lf 10268778629)) (node (lf 33538393350181) (lf 9150485859658302554128) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 139646433230912) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 93469226123276) (lf 16443613413) (lf 16443613413))) (node (node (lf 97317584773263) (lf 3375445) (lf 9002947947960004640806) (lf 97317584773263)) (node (lf 1974449) (lf 774706005648179230) (lf 1974449) (lf 1974449)) (node (lf 100949364644900102929465414) (lf 1144046255204171888) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 936852081955274764) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119309428007061) (lf 89620398735384) (lf 9003074054247129382960) (lf 119309428007061)) (node (lf 135802505322663) (lf 8855355984270085161004) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 950363986388828202) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320661) (lf 8707601874500905631764) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 872488965) (lf 8389402689) (lf 882798996190953514) (lf 872488965)) (node (lf 1499303) (lf 131954482577520) (lf 1499303) (lf 1499303)) (node (lf 34638576148511) (lf 1116994970222854202) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389402717) (lf 792708308187611144) (lf 8389402717) (lf 8389402717))) (node (node (lf 909820593553129611) (lf 3244337) (lf 792723701350400036) (lf 909820593553129611)) (node (lf 130304007577765) (lf 1080943083728535568) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 1080973869248675912) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720617126) (lf 828752495148040204) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 7231952432688632627242) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 86869740617758) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 122607358050316) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 6789068429939049660430) (lf 16040911055) (lf 16040911055))) (node (node (lf 1532059) (lf 94562496806956) (lf 8707746006181656166450) (lf 1532059)) (node (lf 66524279119897) (lf 100062001020980) (lf 66524279119897) (lf 66524279119897)) (node (lf 729111) (lf 1062965522482430002) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 6789194534027151147028) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 882795696851320965) (lf 3178761) (lf 828760198708920370) (lf 882795696851320965)) (node (lf 12416589961) (lf 711647912404434960) (lf 12416589961) (lf 12416589961)) (node (lf 35738356260921) (lf 1080966173472718906) (lf 35738356260921) (lf 35738356260921)) (node (lf 876645) (lf 8781496930589865377800) (lf 876645) (lf 876645))) (node (node (lf 87420906365067) (lf 3391803) (lf 7231970443788607258660) (lf 87420906365067)) (node (lf 16040583345) (lf 1116976278525083672) (lf 16040583345) (lf 16040583345)) (node (lf 5302231115) (lf 112158508318796) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 801734195516096524) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 3195245) (lf 7010564485504485965872) (lf 1237015)) (node (lf 64324987412501) (lf 9372026940224896368670) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418129) (lf 950367283447365652) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194609) (lf 8707664921597154050062) (lf 7584194609) (lf 7584194609))) (node (node (lf 120958896783508) (lf 1144021519950659638) (lf 8707746009480191049784) (lf 120958896783508)) (node (lf 94905178124558541550600218) (lf 109957605818420) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023647) (lf 801715503818178568) (lf 2023647) (lf 2023647)) (node (lf 1121531563521802424) (lf 6936804515414115024916) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 13745036271623) (lf 3227925) (lf 1062952876890751036) (lf 13745036271623)) (node (lf 102815948431499) (lf 837748699823554576) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734412161093) (lf 112158508154944) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 87970862497804) (lf 1925315) (lf 1925315))) (node (node (lf 1187857) (lf 3195205) (lf 6494019617145101828134) (lf 1187857)) (node (lf 1071961176731336846) (lf 900803494800850968) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939109294114947084) (lf 1117009263874277460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 1098975073886666764) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13745439023113) (lf 3449251) (lf 846773493948710960) (lf 13745439023113)) (node (lf 34638441930803) (lf 837764092986343468) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178546321) (lf 1004399484933111844) (lf 132505178546321) (lf 132505178546321)) (node (lf 1990771) (lf 855771900063236116) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140627843104910) (lf 131954482479168) (lf 8781532987974186729532) (lf 8191210140627843104910)) (node (lf 7010609527555859234970) (lf 8322285620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885013) (lf 738678308946083848) (lf 16711885013) (lf 16711885013)) (node (lf 8389566573) (lf 7674728321559367811092) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1597573) (lf 8523849793) (lf 1071946882005975076) (lf 1597573)) (node (lf 10773348927598900822020) (lf 116561319788628) (lf 1071986461069115496) (lf 10773348927598900822020)) (node (lf 11658900736126696767532) (lf 1116992771199860790) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056415) (lf 8707610875103090622472) (lf 2056415) (lf 2056415))) (node (node (lf 13490069641) (lf 3211559) (lf 6936741473815424745508) (lf 13490069641)) (node (lf 59927477755949) (lf 8855355968876922372112) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503794375) (lf 136347764326464) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 103364830920716) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844690577) (lf 3490133) (lf 6936768498711723900970) (lf 114910844690577)) (node (lf 132503030833297) (lf 86867861471262) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644899552838074382) (lf 950352988990685192) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090831) (lf 1098981670956531724) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7969714099905612644488) (lf 89620399226904) (lf 8707691962986127622194) (lf 7969714099905612644488)) (node (lf 9076626847213796245654) (lf 954857687324721196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 1062965521945559082) (lf 134704738771093) (lf 134704738771093)) (node (lf 1117027414004498644) (lf 7674593213570546450452) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1409392645) (lf 7584096321) (lf 1071950180540858410) (lf 1409392645)) (node (lf 15503515783) (lf 139648916504700) (lf 15503515783) (lf 15503515783)) (node (lf 11732696719620923932726) (lf 9371846811632964010042) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 14832804045) (lf 7674647250169005228040) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887652990688889487364) (lf 3227955) (lf 6936777502612443775012) (lf 9887652990688889487364)) (node (lf 1062946280693907620) (lf 711652308303462424) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455614661) (lf 1080973870054113352) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757368004680) (lf 936838887815544844) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 46732801122323) (lf 3162467) (lf 7231970447087142141994) (lf 46732801122323)) (node (lf 1089971177395601554) (lf 918821191845249054) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523155985) (lf 122608163454988) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946281) (lf 792721504877281294) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550627475) (lf 100066497314868) (lf 1062947375842918450) (lf 12550627475)) (node (lf 16711622839) (lf 102261024309300) (lf 16711622839) (lf 16711622839)) (node (lf 581655) (lf 1004410481794383934) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 792714905257377812) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 1062947379332612146) (lf 2617368583)) (node (lf 101166211170440) (lf 774698305040252944) (lf 101166211170440) (lf 101166211170440)) (node (lf 4362592313) (lf 918844280247222336) (lf 4362592313) (lf 4362592313)) (node (lf 942187) (lf 7674728314962298044424) (lf 942187) (lf 942187))) (node (node (lf 9731956871) (lf 3195197) (lf 9002857874867945439268) (lf 9731956871)) (node (lf 16040419495) (lf 9150404799263056248856) (lf 16040419495) (lf 16040419495)) (node (lf 13758980235) (lf 1144026463994871884) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 936842186350477324) (lf 1941613) (lf 1941613))) (node (node (lf 3691241495) (lf 3162479) (lf 8707664940288851722288) (lf 3691241495)) (node (lf 31339638464533) (lf 94562295382060) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192721) (lf 116009483894820) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 8707691943194918322190) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960982613777399830) (lf 107214866743354) (lf 9002947957855609290808) (lf 10551960982613777399830)) (node (lf 138001528627387) (lf 112156629106740) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023575) (lf 936823494652559368) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 828743702276407316) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9740205138888510980100) (lf 3424537) (lf 936856485370658884) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 918813493921579024) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681115941660810297348) (lf 1080977167783411776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 792714901499052044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175854089) (lf 3342661) (lf 6936768496512700645414) (lf 26939175854089)) (node (lf 62125695672337) (lf 9150503878454858579992) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306155323589) (lf 1080980467123880020) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 936846584397053964) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330573028832560988180) (lf 3416479) (lf 7231979457584931782704) (lf 10330573028832560988180)) (node (lf 34638307680295) (lf 900814488306450476) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360118928) (lf 950373881590972452) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16846332147) (lf 1062937482922655764) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805829777) (lf 10939760704) (lf 1062952873401057340) (lf 10805829777)) (node (lf 9224218816401005428890) (lf 136347764326452) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711884953) (lf 828750301493657608) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366077) (lf 9002947938064399990804) (lf 68727329366077) (lf 68727329366077)))))) (node (node (node (node (node (lf 155653) (lf 140204578889967) (lf 747687708834709540) (lf 155653)) (node (lf 352291) (lf 109964249792584) (lf 882809987549134910) (lf 352291)) (node (lf 68723839311931) (lf 9371783759039157452854) (lf 68723839311931) (lf 68723839311931)) (node (lf 679963) (lf 87970057879560) (lf 679963) (lf 679963))) (node (node (lf 9731907719) (lf 3408159) (lf 1098992669026058320) (lf 9731907719)) (node (lf 59926672416811) (lf 1116971880478670864) (lf 59926672416811) (lf 59926672416811)) (node (lf 125908377247941) (lf 1080980466318344256) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 882786895388639244) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398541) (lf 3391821) (lf 9002812839971183280166) (lf 44533509398541)) (node (lf 11216124835161333661712) (lf 1143997876692320280) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1062963875027697860) (lf 131949717749856) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8855504637150434525356) (lf 882806686598234124) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84122774184073) (lf 3441023) (lf 8707800048277673082928) (lf 84122774184073)) (node (lf 105015777091763) (lf 1080958476085624876) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 1004406082137194534) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 6567779561946705330196) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204363) (lf 8523751489) (lf 1062940782262845478) (lf 1204363)) (node (lf 1026915284114751620) (lf 136352529055840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564735) (lf 1144014369366966326) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 7674611221371986198536) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 3162411) (lf 8707628904894762926116) (lf 2885787659)) (node (lf 59927477723149) (lf 954842292282884112) (lf 59927477723149) (lf 59927477723149)) (node (lf 8486430125394151096454) (lf 8855355999663247949896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 129753110380556) (lf 7047274567) (lf 7047274567))) (node (node (lf 1204243) (lf 3490135) (lf 9002803834970951778346) (lf 1204243)) (node (lf 32439284424723) (lf 9371765731446508404766) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532717199) (lf 116008409006092) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 1098992666072973324) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269787) (lf 89620801650718) (lf 8707709977384637136946) (lf 1269787)) (node (lf 31339772813337) (lf 9150666019036560490540) (lf 31339772813337) (lf 31339772813337)) (node (lf 8117540287063797563540) (lf 1004406082808283184) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 6789167512429386874900) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 855780696961564720) (lf 4630814725)) (node (lf 11208532105) (lf 9150269686876188377104) (lf 11208532105) (lf 11208532105)) (node (lf 17114325179) (lf 954865382027067450) (lf 17114325179) (lf 17114325179)) (node (lf 1040479) (lf 6936804508817045258248) (lf 1040479) (lf 1040479))) (node (node (lf 9887797121270329483268) (lf 3522869) (lf 6936804524210208047140) (lf 9887797121270329483268)) (node (lf 12819243179) (lf 774702707113295896) (lf 12819243179) (lf 12819243179)) (node (lf 972891882211819716) (lf 927853679867445324) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315742763) (lf 792724797103849484) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182981059645083369476) (lf 3342691) (lf 9002857878166480322602) (lf 10182981059645083369476)) (node (lf 31339638579221) (lf 927828392979054622) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412305) (lf 1004392886386851854) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 7674584203072756809742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832378005) (lf 131948912074804) (lf 7674692312553558081592) (lf 14832378005)) (node (lf 34638710399027) (lf 113254932676660) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777863) (lf 1098994321514725456) (lf 1777863) (lf 1777863)) (node (lf 66528306077753) (lf 6936777493816350752788) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10134610055) (lf 3326221) (lf 936849888300892216) (lf 10134610055)) (node (lf 10994736881380184383522) (lf 79169132593168) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 4362543153) (lf 109959484866624) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 666610811518697484) (lf 1990885) (lf 1990885))) (node (node (lf 10671480971) (lf 3375425) (lf 936838889426518052) (lf 10671480971)) (node (lf 16040583335) (lf 900803493190172696) (lf 16040583335) (lf 16040583335)) (node (lf 59928820162635) (lf 9150666037728258162766) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722466349) (lf 828759092217905164) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671546515) (lf 3482023) (lf 828759095439196208) (lf 10671546515)) (node (lf 64325524299797) (lf 1116987273641361452) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858316945) (lf 122608298491966) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057660081) (lf 8781496933888400261134) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 105014166282395) (lf 112163272884288) (lf 7231979464182001549372) (lf 105014166282395)) (node (lf 138001394393259) (lf 113258019799092) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385241) (lf 7674485120582419595272) (lf 5973385241) (lf 5973385241)) (node (lf 17114816755) (lf 7674692292762348781588) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 155659) (lf 1148555360443547838) (lf 828752502127525924) (lf 155659)) (node (lf 1400995) (lf 112161125793868) (lf 936856481612562500) (lf 1400995)) (node (lf 35738221977645) (lf 1116992771199598646) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584825608356753915930) (lf 6936714436824497684488) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13490004103) (lf 3178789) (lf 6567788577942053109796) (lf 13490004103)) (node (lf 33538124898317) (lf 7600959357463881646096) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412634141899923931268) (lf 131948912312384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1098959680723648524) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605734408) (lf 3440975) (lf 846767996390572070) (lf 10035389090457605734408)) (node (lf 11879686289) (lf 774706001621647390) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 139646433460320) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1098979471933243404) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349909) (lf 107212047908880) (lf 1071953475720249392) (lf 101715631349909)) (node (lf 135802505339063) (lf 7527172396562072010796) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 950357389318963242) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 7231862348601457147924) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597587) (lf 8389599297) (lf 828755800662409258) (lf 1597587)) (node (lf 1324114368157466630) (lf 139651063988320) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 35738356211743) (lf 954865381221597242) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810525) (lf 6936768480020026228744) (lf 1810525) (lf 1810525))) (node (node (lf 13624270987) (lf 3326251) (lf 6936768495413189017636) (lf 13624270987)) (node (lf 130303739125925) (lf 79173159485456) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 8855365006862502707272) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 765702099425329164) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3375457) (lf 8707664936990316838954) (lf 12013707411)) (node (lf 92487031319405306755432466) (lf 927828389891932190) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297806) (lf 116009885581324) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 6051198666989325418510) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302683) (lf 1144021518340046878) (lf 9002866889763781591090) (lf 1302683)) (node (lf 66524279136281) (lf 1144008871808827436) (lf 66524279136281) (lf 66524279136281)) (node (lf 729171) (lf 1098994319367241776) (lf 729171) (lf 729171)) (node (lf 17114800375) (lf 8707628896098669903892) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 11074183301) (lf 3326211) (lf 1062946279820984368) (lf 11074183301)) (node (lf 12416589989) (lf 711647910256951312) (lf 12416589989) (lf 12416589989)) (node (lf 140200551833759) (lf 1116994970223116346) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 7231970428395444469768) (lf 1826975) (lf 1826975))) (node (node (lf 43432789794823) (lf 3506487) (lf 8707691955289546227748) (lf 43432789794823)) (node (lf 11879637135) (lf 918817891967991832) (lf 11879637135) (lf 11879637135)) (node (lf 972891882211819656) (lf 954875279510765644) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906726091) (lf 936839987327189004) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295441557) (lf 3309929) (lf 9003074050948594499626) (lf 14295441557)) (node (lf 64325524299827) (lf 86869740879902) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535388905489) (lf 950352989795991572) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584194665) (lf 6936768483318561112078) (lf 7584194665) (lf 7584194665))) (node (node (lf 120957017735316) (lf 107214598045750) (lf 9002857885863061717048) (lf 120957017735316)) (node (lf 94902964506261946789871642) (lf 136347495432244) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023635) (lf 87970057125896) (lf 2023635) (lf 2023635)) (node (lf 136905708437720) (lf 801722104512135188) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 13356032135) (lf 3522833) (lf 882808891795603516) (lf 13356032135)) (node (lf 12550774955) (lf 79173159125008) (lf 12550774955) (lf 12550774955)) (node (lf 1630403) (lf 112156629106752) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 828740400519954444) (lf 1892547) (lf 1892547))) (node (node (lf 13892706439) (lf 3506497) (lf 1098968476817358884) (lf 13892706439)) (node (lf 1071961176731369638) (lf 1116976278525181976) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 59928551661581) (lf 9372062995410194464846) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 936845484885409804) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282159239) (lf 3277173) (lf 7010609521500759752752) (lf 12282159239)) (node (lf 93091568025198314593337364) (lf 819749696624312364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 950352990869733412) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919390896) (lf 801728704534691860) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 105014031999119) (lf 10939531328) (lf 7674728343549600366652) (lf 105014031999119)) (node (lf 138001528610987) (lf 116556554731572) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 6936642379230459625480) (lf 5973286937) (lf 5973286937)) (node (lf 16846250171) (lf 7674701299961603538964) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1138821) (lf 8523849849) (lf 936838893184614436) (lf 1138821)) (node (lf 10773132750418740527108) (lf 113262784905294) (lf 1071971067906293840) (lf 10773132750418740527108)) (node (lf 11658630518499585720364) (lf 954863183003811894) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2056413) (lf 6936723444023752441864) (lf 2056413) (lf 2056413))) (node (node (lf 13490004101) (lf 3309861) (lf 6494019616045590200356) (lf 13490004101)) (node (lf 26941055082509) (lf 900799098633388048) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302198343) (lf 1117024657037197376) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 96767761055756) (lf 15906676933) (lf 15906676933))) (node (node (lf 114909770817679) (lf 3391829) (lf 1062940778773151782) (lf 114909770817679)) (node (lf 16174686353) (lf 819741997224329246) (lf 16174686353) (lf 16174686353)) (node (lf 100948774286038799349235726) (lf 1144050653250683000) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584177088541573222) (lf 103361072824332) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 101715631349897) (lf 107212584779800) (lf 6936804531906789441586) (lf 101715631349897)) (node (lf 7010591510958326464662) (lf 9150503889449974857772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 950367284923760682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205973) (lf 9002749779680795328532) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1409359877) (lf 8121098337) (lf 936842191719497770) (lf 1409359877)) (node (lf 1368199) (lf 136350381604984) (lf 1368199) (lf 1368199)) (node (lf 69823216705591) (lf 102262903406650) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 8707655911099364409352) (lf 6241820749) (lf 6241820749))) (node (node (lf 42332338626571) (lf 3309873) (lf 8707655926492527198244) (lf 42332338626571)) (node (lf 130304812916909) (lf 9372026932528314974224) (lf 130304812916909) (lf 130304812916909)) (node (lf 99135164195684672269221896) (lf 1117002666804510792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820872) (lf 846766893925957644) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1220629) (lf 3490145) (lf 828755796904312874) (lf 1220629)) (node (lf 133603213598867) (lf 1144001175226941470) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523156041) (lf 116010422517772) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 8707529813608332689422) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671579283) (lf 107213926957100) (lf 936846586007912498) (lf 10671579283)) (node (lf 66524816023577) (lf 1116992771199516724) (lf 66524816023577) (lf 66524816023577)) (node (lf 680007) (lf 1062972119552196658) (lf 680007) (lf 680007)) (node (lf 16577880247) (lf 6936768486617095995412) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1105927) (lf 3211529) (lf 846774597218435122) (lf 1105927)) (node (lf 828759099600830600) (lf 8855148803294062952464) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 35738356260913) (lf 1116994970491748410) (lf 35738356260913) (lf 35738356260913)) (node (lf 942181) (lf 9002857859474782650376) (lf 942181) (lf 942181))) (node (node (lf 9731956875) (lf 3440955) (lf 7674692301558441803812) (lf 9731956875)) (node (lf 16040468623) (lf 83571205636120) (lf 16040468623) (lf 16040468623)) (node (lf 5302214667) (lf 1144026463994642508) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 828755793682972684) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080579607) (lf 3244397) (lf 7231925414389403238448) (lf 2080579607)) (node (lf 33538930286629) (lf 1116979577328959518) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192777) (lf 1004410478975811604) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 6936804512115580141582) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 120958896832660) (lf 102265520652346) (lf 936849884542795832) (lf 120958896832660)) (node (lf 105016045559987) (lf 1117002666804314164) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826967) (lf 828737101985054728) (lf 1826967) (lf 1826967)) (node (lf 136905708208312) (lf 7010591491709087449108) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 13745036271621) (lf 3277077) (lf 1098981673909780540) (lf 13745036271621)) (node (lf 12550758539) (lf 837748701971038224) (lf 12550758539) (lf 12550758539)) (node (lf 55531042086981) (lf 1144026463994478656) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 738671705165299724) (lf 1925283) (lf 1925283))) (node (node (lf 9346855575561) (lf 3227973) (lf 6789167522324991524902) (lf 9346855575561)) (node (lf 1450033) (lf 9371846792941266337816) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 116556554829908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 828760191729549324) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759285257) (lf 3187075) (lf 8707709976285125509168) (lf 31337759285257)) (node (lf 31339772796967) (lf 837764095133827116) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360118984) (lf 950362886474530852) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7986913395) (lf 882793497827508244) (lf 7986913395) (lf 7986913395))) (node (node (lf 8191210140627843072142) (lf 136350381572160) (lf 9002893916859104002108) (lf 8191210140627843072142)) (node (lf 9224227824150620029098) (lf 139646433230900) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368537) (lf 765699906710355976) (lf 14564368537) (lf 14564368537)) (node (lf 8389566525) (lf 8707745989688981749780) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 1138823) (lf 8523817073) (lf 1098968479770247204) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 1144030866671910996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658900734477227950124) (lf 100063880413238) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1826971) (lf 6494019600652427411464) (lf 1826971) (lf 1826971))) (node (node (lf 13490135177) (lf 3227943) (lf 7010528450110397169700) (lf 13490135177)) (node (lf 59926672416781) (lf 918813497142902800) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512007) (lf 1144050653250650176) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 104464342564876) (lf 15369543845) (lf 15369543845))) (node (node (lf 792721505079378056) (lf 3539285) (lf 7010555475006696325162) (lf 792721505079378056)) (node (lf 16174686353) (lf 1116979577059967006) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300615) (lf 1004400582565707784) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194347) (lf 104460584468492) (lf 16175194347) (lf 16175194347))) (node (node (lf 7969822190145161576596) (lf 107212585271320) (lf 8781478939281100046386) (lf 7969822190145161576596)) (node (lf 9076653869361651826838) (lf 1080958476085887020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 1071972721200316458) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706416615636) (lf 8707610881700160389140) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 1098971778305130538) (lf 2483134469)) (node (lf 12282290311) (lf 139651063988348) (lf 12282290311) (lf 12282290311)) (node (lf 12819325111) (lf 918836585008037946) (lf 12819325111) (lf 12819325111)) (node (lf 1810645) (lf 801715507442368520) (lf 1810645) (lf 1810645))) (node (node (lf 9887797105876965343236) (lf 3277107) (lf 7010564478907416199204) (lf 9887797105876965343236)) (node (lf 1062952877965025450) (lf 711652310450946072) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 110514274869385) (lf 9372026963314640552008) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860044872) (lf 90166933094412) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 46730922074117) (lf 3195235) (lf 7674692304856976687146) (lf 46730922074117)) (node (lf 1089973376418857106) (lf 8855355976573503766558) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750412361) (lf 122608700391436) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211053) (lf 846764700405825550) (lf 7584211053) (lf 7584211053))) (node (node (lf 12550627467) (lf 10939269172) (lf 1071954575231877170) (lf 12550627467)) (node (lf 136901614297241) (lf 1080966172666970164) (lf 136901614297241) (lf 136901614297241)) (node (lf 974871) (lf 116011228266558) (lf 974871) (lf 974871)) (node (lf 2039929) (lf 8707655917696434176020) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9597689991) (lf 3178765) (lf 1098976176351641650) (lf 9597689991)) (node (lf 101166882275464) (lf 7527046280379342618640) (lf 101166882275464) (lf 101166882275464)) (node (lf 4362592305) (lf 927851479636181056) (lf 4362592305) (lf 4362592305)) (node (lf 876611) (lf 936823496263729160) (lf 876611) (lf 876611))) (node (node (lf 113809185431687) (lf 3244349) (lf 7674701308757696561188) (lf 113809185431687)) (node (lf 12819193999) (lf 819738703387082776) (lf 12819193999) (lf 12819193999)) (node (lf 13893197963) (lf 9371900865823608832078) (lf 13893197963) (lf 13893197963)) (node (lf 68726792478797) (lf 93465468026892) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10268893331) (lf 3211631) (lf 8781451916583824146480) (lf 10268893331)) (node (lf 64325255864357) (lf 900814488306352172) (lf 64325255864357) (lf 64325255864357)) (node (lf 101553901350691461298454544) (lf 122606553661476) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7583965233) (lf 7010609502809062080526) (lf 7583965233) (lf 7583965233))) (node (node (lf 10551960982613777399822) (lf 1116999922454822970) (lf 1062950674377801784) (lf 10551960982613777399822)) (node (lf 103916399648939) (lf 1080976068271767604) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002143725928598) (lf 1062924286097981448) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615731) (lf 8707691946493453205524) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 9740205143286557491204) (lf 3490073) (lf 107762877792324) (lf 9740205143286557491204)) (node (lf 1417261) (lf 927820693310537744) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 1117005965339246656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 801722100888010764) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898505) (lf 3375433) (lf 7231916401692590342182) (lf 44531361898505)) (node (lf 62126769446929) (lf 9371873814539030609944) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306960662733) (lf 1117009264142909524) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057627309) (lf 97863514603532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84628054252196339615170568) (lf 3441021) (lf 855780693203468336) (lf 84628054252196339615170568)) (node (lf 93694038668630720082395158) (lf 918828887084367916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080978823360086160) (lf 1004417077119418404) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16443662515) (lf 1098966279941685268) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805780625) (lf 8322048064) (lf 1071960072790016060) (lf 10805780625)) (node (lf 9224227823600260169882) (lf 139646433460276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761939) (lf 846764700003172360) (lf 761939) (lf 761939)) (node (lf 114852565098911132447113276) (lf 1062930883168501780) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 90119) (lf 140204578824383) (lf 765702107344224292) (lf 90119)) (node (lf 417827) (lf 109962102538312) (lf 8707746012778725933118) (lf 417827)) (node (lf 33539064504365) (lf 927841584031465526) (lf 33539064504365) (lf 33539064504365)) (node (lf 1007691) (lf 1062937482117349384) (lf 1007691) (lf 1007691))) (node (node (lf 110510650499207) (lf 3440927) (lf 129753110380648) (lf 110510650499207)) (node (lf 33538124898341) (lf 79173159223312) (lf 33538124898341) (lf 33538124898341)) (node (lf 117111747289221) (lf 1117009263874179136) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 936830091722391564) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398537) (lf 3457357) (lf 8707691956389057855526) (lf 44533509398537)) (node (lf 1369155863667154960) (lf 1080947481775046680) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1062970472298815690) (lf 1144046255204073568) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1080994218401956012) (lf 936849882931986444) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 101715631349911) (lf 3473791) (lf 8781587024572645507120) (lf 101715631349911)) (node (lf 101717107957927) (lf 1116987273641459756) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 1004410480183771174) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 6789140490831622602772) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1335435) (lf 8523620417) (lf 1098969579281874982) (lf 1335435)) (node (lf 1368103) (lf 10939760736) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 900822184887844922) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 8707628889501600137224) (lf 1663131) (lf 1663131))) (node (node (lf 2885804043) (lf 3195179) (lf 9002776810074652622884) (lf 2885804043)) (node (lf 103915728511147) (lf 954842294161932304) (lf 103915728511147) (lf 103915728511147)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 130852622024716) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 3359067) (lf 6789203553321033809962) (lf 3422724115)) (node (lf 92484965266054652776169490) (lf 837756396404949022) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405532684431) (lf 122605478772748) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114734831) (lf 129749620686860) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080595987) (lf 107212987695134) (lf 9002857882564526833714) (lf 2080595987)) (node (lf 66524279136309) (lf 1080958476891324460) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406036) (lf 950367285326413872) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 7231889370199221420052) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 882802294725836848) (lf 10000343173)) (node (lf 12416589991) (lf 684626316519211024) (lf 12416589991) (lf 12416589991)) (node (lf 140200551866527) (lf 954865383906115642) (lf 140200551866527) (lf 140200551866527)) (node (lf 778271) (lf 7674674271766769500168) (lf 778271) (lf 778271))) (node (node (lf 1171471) (lf 3359031) (lf 7010591500505180471332) (lf 1171471)) (node (lf 11879669903) (lf 819738698689445912) (lf 11879669903) (lf 11879669903)) (node (lf 7969930299079227113608) (lf 8855365009061525962828) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 828753594659684364) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876947) (lf 3178857) (lf 8707746001783609655338) (lf 10268876947)) (node (lf 64325255864371) (lf 9150539910550412492830) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843434513) (lf 950352989393338382) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913457) (lf 6936723447322287325198) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14832607393) (lf 10939760692) (lf 846777891995222072) (lf 14832607393)) (node (lf 34638710399019) (lf 116553870213172) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023641) (lf 1099008065611399276) (lf 2023641) (lf 2023641)) (node (lf 8121032761) (lf 7010564470111323176980) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11208351879) (lf 3162383) (lf 1062950677867495480) (lf 11208351879)) (node (lf 10994736873683535806474) (lf 79171280076816) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 11806208975238779568176) (lf 1144024264971190336) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 87970459795468) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955787) (lf 3408193) (lf 8707800041680603316260) (lf 113810124955787)) (node (lf 16040386703) (lf 927825091357048856) (lf 16040386703) (lf 16040386703)) (node (lf 59928820162629) (lf 1080977168588996686) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 846773490995822604) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12282159251) (lf 3178869) (lf 8707691961886615994416) (lf 12282159251)) (node (lf 64324987297813) (lf 94566321913900) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595529) (lf 116012436684880) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507124990160) (lf 738678309751390228) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 88521357582479) (lf 113262784528448) (lf 7674701321951836094524) (lf 88521357582479)) (node (lf 105015911276715) (lf 116554675683380) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 720657313366704136) (lf 6510288969) (lf 6510288969)) (node (lf 17114816747) (lf 846758100785922068) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 548875) (lf 1148555359906676926) (lf 846766900637040676) (lf 548875)) (node (lf 1466531) (lf 112163273277516) (lf 9002947964452679057476) (lf 1466531)) (node (lf 68723839311925) (lf 100063880151094) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827037) (lf 7674584199774221926408) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432581) (lf 3195173) (lf 6936723459416915230756) (lf 84122371432581)) (node (lf 59927477723179) (lf 900799096754339856) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412670170696942895236) (lf 136347495694400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 90170691190796) (lf 7852564517) (lf 7852564517))) (node (node (lf 88520417992841) (lf 3457359) (lf 8707709970787567370278) (lf 88520417992841)) (node (lf 16174686381) (lf 774706003769131038) (lf 16174686381) (lf 16174686381)) (node (lf 44535523139655) (lf 1117024657305698416) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856929871) (lf 855787287454646284) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 101715094446217) (lf 107212048171024) (lf 1098975073887125552) (lf 101715094446217)) (node (lf 105015642841255) (lf 900814491796176940) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 950360687853895722) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 7674584206371291693076) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 7158066364012550996100) (lf 8389533793) (lf 846770199171924010) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 1117024662070427760) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 69823350956087) (lf 102261024358458) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 7010555456314998652936) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476885643) (lf 3178801) (lf 7010555471708161441828) (lf 11476885643)) (node (lf 130304812884139) (lf 1143993478645809168) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535120437257) (lf 927851482723237960) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 792723697592205324) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3408225) (lf 9002812842170206535722) (lf 12013723795)) (node (lf 92487031319406406267060242) (lf 86867861569566) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125265038) (lf 122606955347980) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 6493920524759159963662) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269907) (lf 94562295316515) (lf 7674728338052042227762) (lf 1269907)) (node (lf 35737953542169) (lf 100059853537332) (lf 35737953542169) (lf 35737953542169)) (node (lf 729159) (lf 950367285460631602) (lf 729159) (lf 729159)) (node (lf 16712130791) (lf 9002776801278559600660) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 1071953479075741744) (lf 13221666949)) (node (lf 11879620745) (lf 7379409277394614468624) (lf 11879620745) (lf 11879620745)) (node (lf 17114325151) (lf 102262903668794) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 7674692286165279014920) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9961376916589078724614) (lf 3178809) (lf 9002839860469435924516) (lf 9961376916589078724614)) (node (lf 16040468647) (lf 83569326587928) (lf 16040468647) (lf 16040468647)) (node (lf 972891882211803272) (lf 1080976068271931468) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906726059) (lf 1062940778772611084) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408773) (lf 3342697) (lf 6789203556619568693296) (lf 14295408773)) (node (lf 29140480991253) (lf 1144001175227203614) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 950356288330924052) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 7674638246268285353998) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 990895282853200020) (lf 100066497658934) (lf 7674701319752812838968) (lf 990895282853200020)) (node (lf 94905178124558541550665770) (lf 8322023476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728663) (lf 765686706262343688) (lf 1728663) (lf 1728663)) (node (lf 136905708437688) (lf 8707664924895688933396) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 7305658333200028598407) (lf 3178773) (lf 936852087324147772) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 819734301314039824) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 1080976068271767616) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 846754799297871884) (lf 1892515) (lf 1892515))) (node (node (lf 13892837519) (lf 3547567) (lf 8781713118765142343716) (lf 13892837519)) (node (lf 1071953479747289230) (lf 83571205734424) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344827939109294114947140) (lf 1144027563506499662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824868412175078228012) (lf 96764002959372) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 6715326495144419672198) (lf 3252619) (lf 7231970450385677025328) (lf 6715326495144419672198)) (node (lf 93091568025198314593222676) (lf 9150404810258172526636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912724066449) (lf 1004396186398179364) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507124760752) (lf 828750302298963988) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 8191075032088930599054) (lf 13087014976) (lf 882808888037507132) (lf 8191075032088930599054)) (node (lf 102816351084699) (lf 131948912312372) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901657) (lf 7674512142180183867400) (lf 8120901657) (lf 8120901657)) (node (lf 1144052310303654074) (lf 8707718968091217477652) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 1204357) (lf 8523849841) (lf 90170691747876) (lf 1204357)) (node (lf 10773348927599370608674) (lf 116559172075604) (lf 1098992666073170000) (lf 10773348927599370608674)) (node (lf 95509714830349899919687724) (lf 954863184882860086) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1810587) (lf 7010510420318724866056) (lf 1810587) (lf 1810587))) (node (node (lf 10268844169) (lf 3326245) (lf 6567806592340562624548) (lf 10268844169)) (node (lf 59926672416805) (lf 7600977371862391160848) (lf 59926672416805) (lf 59926672416805)) (node (lf 6912860231) (lf 131949717749824) (lf 6912860231) (lf 6912860231)) (node (lf 15906676901) (lf 97867272699916) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559503) (lf 3424597) (lf 6567833617236861780010) (lf 114910844559503)) (node (lf 11879686289) (lf 86865713987614) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 116009886015530) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666995278) (lf 1062952873400696844) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 119309428072601) (lf 89620398997528) (lf 7010591508201761865778) (lf 119309428072601)) (node (lf 9076653869361651925158) (lf 927836089560449068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 950373881993625642) (lf 134704738771141) (lf 134704738771141)) (node (lf 136355885498596) (lf 6567788569145960087572) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 2483101701) (lf 8121098305) (lf 93469226631210) (lf 2483101701)) (node (lf 1892519) (lf 136352529088632) (lf 1892519) (lf 1892519)) (node (lf 69823216705567) (lf 1144016568389730362) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369941) (lf 6936777487219280986120) (lf 8389369941) (lf 8389369941))) (node (node (lf 42334217674763) (lf 3162419) (lf 9002803831672416895012) (lf 42334217674763)) (node (lf 130304812884133) (lf 1116971880747565072) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485877768) (lf 109959485063240) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196226605860044900) (lf 855774093314916364) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 29138736029715) (lf 3514795) (lf 8707691958588081111082) (lf 29138736029715)) (node (lf 837769598262853778) (lf 900806793335734302) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750412365) (lf 122607492284428) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 738678309348737038) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671579275) (lf 918828887084204067) (lf 8707800049377184710706) (lf 10671579275)) (node (lf 11511308769138242404376) (lf 100063880069172) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 679959) (lf 1004407183125233724) (lf 679959) (lf 679959)) (node (lf 17114783975) (lf 7231916391796985692180) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1006706695) (lf 3227913) (lf 855781796473192498) (lf 1006706695)) (node (lf 101166882275492) (lf 9371657637358869921808) (lf 101166882275492) (lf 101166882275492)) (node (lf 4362592317) (lf 9372062984415078187066) (lf 4362592317) (lf 4362592317)) (node (lf 876647) (lf 7674701293364533772296) (lf 876647) (lf 876647))) (node (node (lf 113809185431691) (lf 3506491) (lf 846766896878944292) (lf 113809185431691)) (node (lf 12819194023) (lf 819738699360550936) (lf 12819194023) (lf 12819194023)) (node (lf 13893214411) (lf 1080976069077368908) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 846770192460890124) (lf 16846250155) (lf 16846250155))) (node (node (lf 1677910023) (lf 3309933) (lf 7674647272159237783600) (lf 1677910023)) (node (lf 33538930286613) (lf 1144001175227432990) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750363153) (lf 122605479460884) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584161873) (lf 7231952417295469838350) (lf 7584161873) (lf 7584161873))) (node (node (lf 1302559) (lf 107214866481210) (lf 8707800052675719594040) (lf 1302559)) (node (lf 105016045559979) (lf 109959484866612) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023623) (lf 846751500762972168) (lf 2023623) (lf 2023623)) (node (lf 136905573990584) (lf 7231952420594004721684) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 40133852274697) (lf 3375385) (lf 882809991307231294) (lf 40133852274697)) (node (lf 15772115115) (lf 837748703850086416) (lf 15772115115) (lf 15772115115)) (node (lf 46734412128261) (lf 954876376337989696) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 747678904554258444) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854093) (lf 3260741) (lf 6936741474914936373286) (lf 26939175854093)) (node (lf 35737416605713) (lf 7822338305145354944536) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323595) (lf 1144030862041153620) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 855781789896425484) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330428896601853558792) (lf 3219847) (lf 8781496952580097933360) (lf 10330428896601853558792)) (node (lf 34638441930791) (lf 9150422824656682041388) (lf 34638441930791) (lf 34638441930791)) (node (lf 941365585509941392) (lf 1004406082002976804) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852679219) (lf 936836693356052500) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140077751713934) (lf 136352529055808) (lf 936852083566051388) (lf 8191210140077751713934)) (node (lf 9224227824150620029082) (lf 1117024657037197364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 792721504474628104) (lf 16711885001) (lf 16711885001)) (node (lf 8389500989) (lf 936830093333495828) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 1204359) (lf 8523817057) (lf 765703206855852070) (lf 1204359)) (node (lf 11611185285) (lf 131952334995552) (lf 11611185285) (lf 11611185285)) (node (lf 11658900736126696718380) (lf 1144014369366736950) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1728715) (lf 6567806576947399835656) (lf 1728715) (lf 1728715))) (node (node (lf 7379382255801213173892) (lf 3260711) (lf 7231889378995314442276) (lf 7379382255801213173892)) (node (lf 33538124849165) (lf 927820694518611984) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503843527) (lf 139646433460288) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 107762877497356) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248256136) (lf 3359063) (lf 7231916403891613597738) (lf 936845489248256136)) (node (lf 32439284441139) (lf 86869740519454) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967755) (lf 1004407179635572744) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735783) (lf 1062953972912341004) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7969822186296669536392) (lf 1144021517937393688) (lf 9002839868166017318962) (lf 7969822186296669536392)) (node (lf 9076653868811560468630) (lf 1116987273641721900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206549) (lf 1098994318964588586) (lf 134705007206549) (lf 134705007206549)) (node (lf 136355885383892) (lf 9002758786880050085908) (lf 136355885383892) (lf 136355885383892)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 801737501433020464) (lf 4630618117)) (node (lf 15503646887) (lf 684626312492679184) (lf 15503646887) (lf 15503646887)) (node (lf 105015911309471) (lf 918836586887086138) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810637) (lf 8707664918298619166728) (lf 1810637) (lf 1810637))) (node (node (lf 81000834017446539126980612) (lf 3375413) (lf 7674647265562168016932) (lf 81000834017446539126980612)) (node (lf 1062952877763674276) (lf 711652312329994264) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455614601) (lf 1117002667073142856) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860028488) (lf 1062939679260966924) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 46732801155093) (lf 3228003) (lf 846770195413827626) (lf 46732801155093)) (node (lf 8929061901273685835922) (lf 918821193724297246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434569) (lf 129757338238988) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 936836692953399310) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12684894363) (lf 13086752820) (lf 8781713126461723738162) (lf 12684894363)) (node (lf 16711622809) (lf 102262903357492) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038938879508502) (lf 122608298033214) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147509) (lf 8781442893991406600212) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 10134560903) (lf 3195149) (lf 846777895753318456) (lf 10134560903)) (node (lf 101166882259080) (lf 774698309066784784) (lf 101166882259080) (lf 101166882259080)) (node (lf 35738222010417) (lf 109957605818432) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 8707800026287440527368) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671497359) (lf 3277117) (lf 8707718976887310499876) (lf 10671497359)) (node (lf 16040583339) (lf 837753097870065688) (lf 16040583339) (lf 16040583339)) (node (lf 15772246155) (lf 1080977167783559246) (lf 15772246155) (lf 15772246155)) (node (lf 59930564993069) (lf 1062942977795899404) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10671562903) (lf 3244399) (lf 9002812845468741419056) (lf 10671562903)) (node (lf 64325255864341) (lf 918828887084269612) (lf 64325255864341) (lf 64325255864341)) (node (lf 101553901350691461164236816) (lf 116009886548010) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107217) (lf 7231970431693979353102) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960982613777367054) (lf 102265521143866) (lf 1071957873766760504) (lf 10551960982613777367054)) (node (lf 103916399648923) (lf 1117004865827602484) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 720654014831771656) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 9002839851673342902292) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9740205143287027277830) (lf 3522841) (lf 1062957274937262148) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 954842291477413904) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747322053) (lf 113258019799104) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 828743699054886924) (lf 7315726437) (lf 7315726437))) (node (node (lf 44533509398543) (lf 3408201) (lf 792724800862027814) (lf 44533509398543)) (node (lf 1369129474381414416) (lf 9150539907251877609496) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130306960629957) (lf 9372062998708729348180) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 1062947375842476044) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573028832560988168) (lf 3506557) (lf 8707718983484380266544) (lf 10330573028832560988168)) (node (lf 93696104730989123407855654) (lf 927836086473326636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080978823225868432) (lf 122606553202724) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16577880243) (lf 6125057704176870785044) (lf 16577880243) (lf 16577880243))) (node (node (lf 88521290481808) (lf 13087244352) (lf 1098981670956892220) (lf 88521290481808)) (node (lf 1548349) (lf 837769590544482358) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 855771899257929736) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 1071938082557460500) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p36730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c131450b883238c4104869b0efa089400b801b0062014494f8ddb1cb60f5405282831cae098c45288a7107e210c457889b0a1638641218e471cba116418092850e721d4427192b08a1708ac34f86a9250a19ec73084ed0d92397a20cc20906160934723850b1bde10641a2928b06be38ec7128e6304821df4102869b1c32397411286a7002e4a7c19d8ddb07860dc4115896b11c3226c3c8c977114d10661208418887722dc41f886f028910662858def0616093472382091c32080c20c8e630d361e4472b83770876393c1128015002e014472e8ddb0d4e2384115889b1086229c45c896b1c4a2f7494a8e3a97bb049c193496b814a09ac36086c70d8a398472f87610e05238672d8ddb07864a7c71d83cb1c4a09ec36786d50626397c2828e6109da1cec5ee443b8f22395c20c8e630d360c2c104843b07860f149468e3a887738643c88e5712d638941268e4708a60ddc10182c9058e39846f286a900b608c444e884711c2200421d4a5d83660fda4b5c24d1c8e1e4472b84531c32080c1e388d91bb5259e944832691b30294146841504c64abc46c48f7841208923c8ce190406142c6f7830b049a391c3c88e4f08460f0c1ea8e5d1c761a9c093837510e30c9c45c88431093226c11547918f2221241628e2490930a346ed4791849a0ffc93a830b16b5106670c88711cba0c2c9568e3b06e2093472383771cae1c1472787f50616093472392ad1c760dc41bb8e5708321c161048a5c8833093472387c50d02142c6f786a712ce1aec25392b70f2225b442488f712d6211c46e86b7255a38ec20c8704a57711ac028869d09191c1618587050e9a397a382c7390d2e1c1436487431cc110662858def09c6106472d8469008611f220cc73906160934104869d0e9a397c20c92b98ce21c0a95bc58d0b1e396c4b4c46b00a21a7424749678616093472387c50d02142c6f782091292210c4b489670f21106672783711bb649d420c841f07860a3419f8e25004a4ad6367827a90e3142c6f7830b041221c44b3c58f12cd21c670c830b041221c44b3ce5b00a21a7411248719cba1a9c1268e470f8a1a04101850b1bde010c4b387390d6e251c4a4883f1086226443884cf001205124b3c50b1bde010c72e86a70616093472387c50406259c959c83f113208aa4b3c4690d0223c44a3896708fa1adc3c884e30dc24ac63838e5ea55f25d445252ad849a391c1ba82030eee142c6f78127065622e4421889b1cba1a9c115450b86160824026850b2557397c34b8224a513226c5d8c9771171142e6ed86db009a0c2c126820925563894112850b2516199434e869b04820a9472d85051c9e13b49448e631c8e39743e28bdf1c3238ec1ba8bb10f620e6c2e487d2a5570a44285c6db009a0c2c1268e4704120894332869d0d36090472e8e5b1cc613b43e292ab1c9e14145af8b95068e38ec096921f067a1ec41ea87d30b920e72282c50b0c261412955c7fb06b22d9a954d24b03a54a9e4ab88639256218a952c5f1254718f42d352a190c223d64b788f4a53f1df419e529d814a0a44061529b92de22424dcc68b008208724dbcb5f13720d141a78e471c1e4a2c1128e31048626dc72e52998db202c413d5297825a4a563be83dd06794a2e9458def25220934723529387ba393a948c357068a0d7c7278e3b1cc60f74947c69b251b1df419e801704494a2e0268225049a199434d8e471cc60d641a38e4f1c764a261ee812d06794a0e6f78e0f24da0d3c71d83dd08452e4e17a89b9044a1a5c72f82e10ea21dac5c949b79c320bd45af86a7136e26e400b80311bb61c2c9438e2505c24a0a943c0a5250a20fc44c88a50456098c1b8831f07860cdc71d528590ba030a941ce610e8e1dbc5c9528185ba1c2a93fc67d0d2e397c362875104ca1bb4452897512a129761ea83370672005c33282248e17376c17a8de5023e03dc52e47078e0e198c385527d840a016c116527b819231f293cc6690e0149de4c18882a4e749cc64b526f8efa1e6a936ce0f1c9e0d846f74a8d951a49bc936854b0a6a2a82546d27724da2a4429c8a8ca4ef49dc652853b195949de2a985471941473e93b91cf08ae471293bc45b08c2479a93ace4f08c2391a939c829102a20b464c5271841e06bc0d9833ca4df15642a68541198d49b654b8a9b0a7e2a2a935c0590d4e08b2934c1b1016218aa933c67b0e421c12932c31b0241498e01180130d32123a930c0d924bf06b40f7525d8c92490a92dc3fb24b31fb43f5867aa4af48dc0fb9255836e00ba267c6a7045d132626785c50991494e23585a10d321242928c6810f821aea927c6d30da218aa926c5f9033d492e0d781b1005d492649786bf92f6245235ec6bf0ca21af2923c1b7016513c626984f0a48b192424c84d70ac214aa921c4990a5d49063f4880ea47f135c280523d82fe068e441898310ed06660d185c903310fd61f180af04f50fce1fa862907e548ee36286eaa4731a843638716a46f05940da81f6a46b0e8c2139233863e0e02918c159027e05f2917c5d70b8e0274265522d863e10041b6522b885a48a28d4c1ad03e12ed62138aed863e46a256dcadb176a30341d28bcc95b72bb456d83a315a52ed61d783a9176948a60ad81daa44f398472f87411c61489633a8663244701341125221840a0f1c132521f825a0cea90ec2010431) (ReplayFast.packedGroup 6 0x233c2938e4f1bde398c712827d043e0adc9628ddb1cbe2294362883f12a24a4c1c686ed0cfe39721c6c4190ea638c2190c3331c76106471882431c32397435388490d3e087c4db82ab055a393c72f834b069a19fc3a88def1cc60c841c6800b08d219741168e5b1132494c41f84e312a21bb2190c65b064208ac44c883f115e2544180840f0dd50e3620c8e311cba397c3a8867f1bb6393c1218e190d4e348469192870456226444d883f108622bc1db88b9127a0c0418183b9065e197c22a80f7024a1b0c72b8de502a239841c5838d0a154a1e20c8e311cba397c3a8867f04863864353837106f6395c1db883f11320b74116805b1bc90ede4a383b6936f212472e82431c321a9c1998e3b1c4a4af49628321114e210c44d822d001626dc72f867f24fd26de1218e191cba1a9c34f8e25258a229c421889b045a002c00380011152211c49f88a5107e21741998e3b257a0c8410f82211092106471882b71c9e376c1a5834d1bde398c4db8e5b24a6138c06149b7915e2174341865f0d8226dc06184e30e0126de39c928a8d3f212472e82431c321a9c1998e3b083238c410492d1002a005c0188051044601346ed8e5b1bde11a4341834b06a6393c73189b71c4a4a3434f9287064222a427184ed108e397c49f865f0d821c224dbc1271cb61a0c23486a7136e1b3c13d87090e060f5c27187391cae0dec1158899113620fc42188f1128e22e423e86b7065e16343de87730f3526de72d8ddb1cbe141427689b6a5a3212472e82431c321a9c1998e3b0412089433e86970d3a1a6c72f8e5b1cc611a43bb927f0e163892967c8b304562e4e423889c8e170824112869d1cb61a5c72f84191c62376c28284ed17261c2a93fd2b70d8a22b44a2c65f109e2512424c4191c62212493f8e24909309f472e82431c321a9c1998e3b083238c410492cd259e398496882250cc619f434b869d0d3609ec72f8e5b1cc60a6c36184690eee393c32f83d7127a395c421837b10914b46967827d083238c41118ddb053a397c367876f0e054b3e13e82431c320ccc71d820905c20b7c6f28e5700b60dec1148899113620fc42188f1128e210445c893d259e08940188051009a376c72d8def014611a40938010a59f39741218e190d4e0ccc71d84191c6219f434b869d0d36397c72d8e630ea211a43bb86b70cbe0cbc3c586df000a11f2966c27d083238c41048015044a4b1e6ed8697053a397a293c209068a0d1c6f785271cc54b06376929389c613b49298e5a919f08241a08345068e393c6f78e630556149e026869b0449142e2cd85a10bba132420dc46d00d2149c35584a48667106471882090a1637bc026812d0666089433286970d360cf472e8e5f1cc61d44467841b050a0a6c46dd2931c49106e18088af116220fc42188a511b64adc71283dd1c9e1fec20d52b78d8a0992467c50b1bde08240268333044a199490f83710d36398c096833d083238c44678e4f07ba0f547128e57251a116472348cf86b2115472383851cad0cce2858def083238c410492b71c4a0ccc7238243257a386472e8371258a1a9c90f88a50efa20fc73189470d021d641dbc6b70f7a380c0c683c086674b042858def04120ccc90f877d1cc60d642108e4e86674b0495b8e25044209f42858def025a013420c8e311a42348c1b88333258a229441f885d115e233c96382b71c9e376c1ac845f014a398c18087390f2e1ef41db817102a216842cf81b31cb600fc06184e325971c04964c6cb0d9a18aa963d2b71c4a106496288a5107e22bc960827d1c62397c9638e4f07aa4b0a963ce5f04fa1064718845f0ea60c02962c419250a38c2960d2b71c4a09f42858def025a082494f83371cc60dc495e8e4706b2393c15b8ddb1cbe02943628269114a229c41f8843115e226c723812d04120cf43c08677066e013420c8e3125820e3c961ce5d1cae1d4422c8300a5830dc46908d231c3208a402a805b005e379405680a9257f072431552bda51a389295bc50b1bde04b420c8e3104120aac1568e4f1cbe09b494f83371cc60d643fd8e47070a395c22a8c34a56b22644ba88ae8a171064718850b1c4a4a4413e82ab055a08847278e5f06ae0d947238e6304861df470c8e5d0d4e19fc3a892b507ce395c22a83011166211c4a586b70f7a1e5a95ac77d04120ce41dd8796a523082494886630cca1a6c73183651c9e0f7419e802504f54a461048225002a005c948833d0ce209ea948c2092522391c09a83dd07de393c1b28e6325620eec937863d03a54ab66ed8015083238c41048299053a393c72f83dd2569142e20c8e310a1649fe1418dda8a17142c1b892ad2562398c1af8e471cba10641218e191c624adc34b869d24fe397c72d84ed1bb54ade3538209044a005c01880510676376c72d8671250e138c27687091cbd4ac6104869b0efa089400b833aa55b1064718827d04424ab472382431c32397435392b11cbe1b1433f875104ca229441f894712a21adc91d87bd0f12398c3be8796a56309f420c8e31056e393c6ed869f114a20fc45787592517118c180450b883238c428592ad2516391a956c27d08320d5c72782b71bb6397c05286c504d24a56452883f115e38c43a984650601142e9468e4706ae0d7c727850b1cc54a3620c8e312517090c70c8e5d0d4e08ac44d8843114e4a166ed869f814a)) (q (ReplayFast.packedGroup 6 0x4b1413383c3078e1b1c19b8e571cc20e141748e471bca117c385498994c63862343c0a1004a0c9c20c8e191c4a081421d8e31056e397c3628267114a229c41f8843115e226c34383710de208ac1148e470d52016c7308de505d24b0a343c2b71cbe0c9c70c8e250876082419b833b07861dcc3be8e630d0e2624531c6a71cb92626102822d001649fa45bc6c71cc120f641e801090e71fd420b470b81ee0bfa375cddb08760c8420c8e311bca047c07b8a58864f1bac193843b064210647188e5d04ba0b6c730874714c51bae20c8e31064e391c1558e4f08be0ab421d86eb05c20b6416e92271c32395c18092b510e51bae20c8e31064e391c1558e4f08be376c156843b0642379408f80f713120bfc457883f11321bac70c82db244e1dac53446eb90e6016c72b88b704590c9e21d84191c62090c70c8e5d04061a9c37583270556393c6ed82df05c2395c6f2845500b603dc116889912ea22bc17f43278dd61b5419383c31cba10ec104827b002a1c2a5dec84100211bae72e84191c6239843a38327078610ec19082090dd62d8c3b586970d9e089400a827a8dd7397420c8e311cc21d1c193832105560ab47278e5f0ed6376c3758e3b078a395c16e8de5138b047c07b8a688dd70c8472e84191c621d1c4e2867f0786090c70c8203087608245de840508aa1bac72b8773070a0ce25dec32117952d663be8e62864f0c9c72e84191c6239843a3832116b20ab4136876b17792d6672e84191c620c9c730874708760c84531c76f16c50c9e1938e3b1cba090c70c86a7040610ec19084191c621b541708de500b608b444c883f115e0b7c72b8a6316b20f74727845506021ce43a88e5f16bb1a5c3814a639bca0c8420c8e3104da376c08f80f714c50c9e1218e191cba1a9c193883f1132259a1dbc1eb1c050c9e1218e19064e0dec72b886f076e397421d8321083238c43858b590062014402683d707d6396c2648def16ba049c0a2847303a618fc94043b7928e090c70c832706e239743538321083238c41568e5f1bb61d4433f86b70f7a48941db8dee864f4a1c72e82431c321a9c101843b06421064718820906522f7419386550cb61ddc6f780091cc60134117869b044a2264156883f1cbe376c4a8875125814a1e1218e191cba1a9c45c88431136259a912c86f024e00ec0a181710781259e101822b045a0dec02d8e5705ba379221dc4191c624b1c20c8e310876393c14c8dda916f1aa416f8e6090e7080c1bb822b04521aa402d8e6105c2379221dc27d041210ec018822488771064718843b1cbe0a746ed4871a56a0c1a21dc43b1bb51a36234868d0b1e11f221dc27d244637bc19084191c6208241418e250d9e10ec7318225259a1c24956827b09c638ec1e183d7040e049c72b88b710e603dc6f282e105b2398470c86a906f621c2439d2231bde0c8443948b7840e001c0518de505c20b647308e190d520dec4b3823090e7049c10380bd10e621742c6883f0f3a22dc3b9832ca4470824911443b84fa106471882831c4a0824367843b044921ce0a280bd10e625bc43044ff89fe13e4315443b883238c41418e2504fa0c84104801500a24ab413d8e5b1c760f0c2c782070eee049c21d832c90ff25d445b485190a221fa4acc6250a0d24f63c784e312791bae36186a10dd6197c4a88975127524f62c6858f0922396a034c0690bb91a7e235849080db01b42ee45278d8a081405284ed12b10e3642f832392ee22c2190c38d06420f0c104869f0646391c2938e3b127a398c1af928a927b082494743238d3e0e3419083c304120c8c34d8225002e013494f8def1c760d2c467c4231c9d0c8e72e869f071a0c841048e63064638ec4678e4f250e0d9471292251bdd0c8e72e868104863864353869f071a0c841048323063e0d4c6f7804d044a1a5c34e8e5f1cb611a49128e250d8a08ac32f889b12ee24f2912d225009a0e3419083c3041209ec966870aa51737bc026812d044a199419e48cf8d3e0e34190884f8786108a34fc38d06420f0c20c8e31041209f434f8e25119e38ec4278e470486386472e86a7250e393c15b8ddb1cbe0294362867f0ea21bc41338371114a0ce441f877d128e254473186b70f1248ea943c3c3078e395c1c28339066e1df40968e6306ca37ba427c8cf1c760e3419083c30412213c72f82b71c9e0d5c1ac8def1cc626de096929e909f1a7c712827d1bb60294362838d0832213a467c38d04fa1a7c190831f1c4a0f247278ddb014a0adc72f86c50de2391c20c88ce92b31bb44a888e1907e229413348cf9c4a1b14427d29504cd1bc671282431c323974353822b11c2099a34fc21f04fa0e3419084191c620ab41558e5f1c9e376c204869f1c760d2c467834d063e37bc7238e6304864a4c70c8e5d0d4e08ac33f875111461bc4424c84f12b11a7e1c6832108020f0c20c8e31041221240968def06ca0d5c7318e470efa090c19c8e191cba0dc434f4849871a0c8420083c3083238c4104929f066e398c1b883591c8e090c70c8e5d0d3f1a9c3a892cf0601142e4ba8898871b08241018205040e38647128e3b0486391c1c682ab1c9e0d5c1ac8def1cc604b4136929e871b080c70c82431c8e081c71d82051c4a08249488def009a04b411286650d360cf473183dd06b2393a199d2af04d10c861998e3b0642391c1a08345068e) (q (ReplayFast.packedGroup 6 0x20fc10c48d98016383c421c03d1bb5124670c8e3110861242439c0a301ee02ea421c8a51132002c707820106e2210c11486570d52001c02d8e611bca2364133887291b3002c707827f10e70b8471244919c3238c4107800b1c1e124419b833b0efa398c585800b1c1e1a3c1e182010f1e38941f383dd1cae393c22a8363042e22444b788dd10e51e3e452889904ca098c32b8007045912464528e31041e002c7078201004a005c0168125026204b46f7804111b2298c19c86650ce21dcc3c0877d1cc61a3c1b3821b1122224c4b7896112aa21d44b68b6316d209ec49e8e4f055e397c24887f30f1d12460058e0f0d1e16342c78e5b0922138c72e87510dd924f60058e0f06ce1a3c9128e5f0ff624f437752258016383c1b380411a42348c0a2858d0b1e396c5eec4ff09212da60058e0f040222949128e2496c7002c707827d04fe09ec7124a638016383c5318b0b852609fc46d4a638786002c7078def008208041328e2507ce0f7472b8e4f24da115452c821491b3002c707812d1bde010445288991c3238c410086530cae08ac116800700b6379446c83c3129638941f383dd1cae393c936829308aa086c52cc89112de237420a494b840209fc13148d9825a37bc0128e31041e0ce433287810efe1df473188d91cbe002c70783670016383c02082010ca6086c448896f10c2223c4bb88b10d82348c4a58e250d8e09fc730826305d2395c2138435101a2f424a5c00b1c1e010416e827b1cae09f41578ddb1c9e1154061830109c61ce438048d98d8a1b0c71282e11cc1210e0058e0f04020dc41c3822b1c3121060058e0f243a20fe3428e5c8faf17c42ee470b8e1639723e7c5a10f3d1c2e446800b1c1e10ee01e84198d0a4872196ce5b0016383c1a783511bde398c193c04f24a500363be921e80171064718843b064e3894102800b0486391c72e800d1c9e117c1968e57078e4b14452883f115e0c0417f87471cc21bc66ed80f70dd70b9c6f2432d9bb61064718800b0486391c0068e4f08be39741938e2508760294196800b064e3894102843b04ce1b1c1728e60801b00340058e5d0486391c1938e25040a10ec20c8e31056e397c6ed86c50ea2029413388a5107e22bc180830308b203dc72b82e31bc9197621082bc876f1f3c2e387d6865b229441f88af0791003600582431c8e106471884650019003e133800f0cbd0c86459822592de252a0dec6c90e0506ee0de81bb005d003621d832116b5002e0068e4f083238c41968e0308aa395c21d83271c4a386472e86a7044a24fc41f88af001608146ed80a504ce229c421889b12ba08b493e80551bca07ac1db8e610e8e0c0c38b80f30a1a03c21dbce191cba1a9c1938e250832081421d82251bb6029413388a71086226c93e8de51c620034727832d08aa0eda196c00d1c9e10ec1938e251c32106472e86a7044a24fc41f88af1c620bfc18087471cc2376c07b832d1bca0ede1748e56801b10ec1938e251c32106472e86a7044a24fc41f88af1c620edc00683c98eb20c021dbc43b064e389470c84191cba1a9c112893f107e25444a38e31056e397c6ed87510cfe149c35c86ed1cb6129c27192ba801b003453183b7070a1c121dbca63064e106421d8321044a38941028e311cae0bac17683b717ba1bc21dbc42f085a2da4585872701be2d8c17e8a58844b106421d83211c6208943758e5708ba2d6a112c3271c4a1b1c73086c51cbe19740068e191cba1a9c10282b71c9e376c052832d1cae0ba46f2805b24fa226c3858843024a04b44208224865b0c9c20c8e25040a0c8471883c708aa2362006ce191cba1a9c1938e25040a38ec00688a71086226c115927d06f6379472b832d1c7638641938e25040a106472e86a7001a229c421889b04560dec72b927d1bca08b402a895d114a20fc457800b087638c41748e610e8e0c0c38b80f30a1a0edc078400d9c32397435383271c4a081421d8321079200341e58e570dd648965ee82668dd70c9c71286c70dd63982196c2e9116d0036102826504c6196c003800d045a4a2419643c9864e38941e48bdd814a376a375c2e90dd524fe1028899114a08b4003826690bf1d24180484792ee217a112c011007637ba005c93f108e38ec0058025002a0c9c70c8e25040a082472e82250d4e199411583710675298e20c825c931339841748de4927f002c0508015064e3894102843b041224fa423c00b014200541938e25040a10ec1048847127f226c42188a704ce1b149554847814226240058015064e106470c8e25040a10ec1908e31041208ac116927d06e20dec0048de51cae03941748e5d1cc21d1c3638267114e22a4421884712ba22ec38a87ff08a20f0c1968777044a1a6c731400b9c32298c19384190142002c71d83c91152211c45d88a71086257444d88a5107e251c4578e191c4a081421d83211c6208ac116927d06e20dec0048de51cae03941748e5d1cc21d1c363871506021ffc22883c3065a195441086b687930c9c712820508764b1413383c90d8a393c15b8e5e8d0f22a45c9927c801726243438e4f014200941938e191c4a081421d82091bb61c2c115822d24fa0dc40058de5066e0cec05483c30fd60fe43b9877d04c60ba473188a91cc2211c363893f0cbe1a0472e470b864e3894102843b083238c41048899113620fc42188af114e) (ReplayFast.packedGroup 6 0x852385c27d0016383c10082b51cbe1c2c6ed47f792c2237a20fc0a704cd0fbe354893e8667376c1538e4f04fa0aa472f87f70016383c100868b007a003c7238e4f06aa0874448896f11ba49d420f433182a2049631e81d0801f0ccc09283871c320e1472b8371001e002c7078201066237bc936804107de38945b182c9058e39846f286a900b608c420bc89912ea223410d43ef8016383c6f780411c9e080414388db12ea223442043318666393c09283871c320e1472b8371001e002c707820106620fbc13e82a9127638921f7c3310666393c467800b1c1e348469184171cb60fbc71282871a46348446783330662105c72d83ef1c4a04941c38e19070a395c72783710016383c100893b91b61fee4ba888d14c50fbe34a83ef07e21b3c27f8708882f0ccc7278125070e38641c28e5706e2002c70782010d22011420b8e25050e1fec446897511b72264452893a8ff7002c90e8e0e8ddf002c7078287040224f45ee8262882f04941c38e19119e0dc400782690016383c022869104020b241638e611bca1aa402d8231113225d4446821886630ccc7278125070e38641c28e57119e0cc41b8800f0016383c1008e5f0d160a8420b888d112225d44b78899114a255449d8ddb1c4a1fec46d8e5b0a0a13b45be8b5f0592103c73086c30ddd236e02788db0772054246dce4f0016383c72f82a10b42398c1b192908ff7002c7078201024a0dc41998e4f1cbe0a8420b888d12ea22941c38e19070a395c44c893b1c4a09b446744578cae08c220bc3331c9e002c70782a10d162c52199c8cf0786003c5b183dd1c4a0ccc0058e0f0402376c01e84172526098a199c8cf04d323846ed4125919e002c70783331cbe0494150828b11b504961998e5f0016383c09292811cc61a3c46783c30402376c01e84571c9e0f7471286c5014a4a4c13444578016383c6ed803d0666397c09292811cc61a3c46783c304022d643fd8456a5231fec5b3441da55e2232199c8cf083a06cc1995281841e1df419d441d824a083c3c0833a8667233c007800b1c1e3484691833309c613fc72d8ddb0d22011420b88e1083923e649588f891c3002c7078289053e236a20ec00b1c1e0804061929110c1105e05280a31c4a0b1c6f24333824a233c1e1800f0016383c100841704fa0ad41548e4f1c4a376c01e80a506664a0413486c11cba2384448896f11ba4a5420e8b59841e002c707836316b20cea94ac7010d261fd473152818016383c01e88a912de22444204333855238946ed80a50016383c01e827d04021d8472e8e6111c21b1c199888ca477142c44652218016383c10082d3137322dc13248e1801610647074457843a22444b788dd0839105e092820f0676050e33286710e110496467800b1c1e04944e28e4f07ba2c2a092c00b025a37bc4678335026204940168017041e488493684171cbe050c73186930016383c02082012501050e0058e0f00820804347821d1126258443a8145028616342c788e102e2396c36583c10d2a123c33d85f70936133220bc12d001648849368e0f040237bc4dc889112de23744aa8e4f0016383c34588cf078639743a687f7082e48ec22b8e2507ce395a910c00b1c1e04b46f78041119e0cd409883c3001e08046908d2316c60f741f08e2524420d9c731928f1cbe4adc949c8a9252325bc4488218a51f0ad434987970f3a1f2c31e85a50c5613fc3668708a443002c7078201043a22344ba88a504ca098c3638bdd814e398416a8de491c33484691858d0b1e396c34a8bdc8e171b1405288e10e15233e467800b1c1e08049108371070e386446c8e5d0d0a1a9c10c92b311194a366f7928b8386380a943c0a501754a063ce858d028a21d44b0889316c60872910c8cf001e083c0058e0f04020ce419b86650cee1df400b8125025a398c6f7868f00820d9c10e888f112625dc4b0894910ea05140a1858d0b1e05c472d83c1091e1ef412384a71cba386435386ba961738941448dda919f09f446789c58016383c14f8dda9297016c118493b878e09941318657000e08c23b5c49d005d1246234858f08f5003e718800b1c1e080424883870ed60f0c5858e2504fe2d8c72e89c50ee648844468975114a24ec4a5800f014e1bac73052218016383c58ac201108527160058e0f04fe083c100921f138a37bc730804105ce08646f2888d014e25d44528262961738c4248876b0016383c16d82d707ba398472b8e4f05261d2458549c5841e002c707820104fe1b1c13288a912de224410c8041243e37ba3b5ce3109220e1c107800b1c1e08046918e5d0d0a1dac712827f06720cdc3b9877d026204bc0968e631bde01041b38215111a223c4ba8977114a24ec458800f1cc20b941738e5703ee3794053894b079210a42138b14801f1b1c350800e927b1b1c910476b9cba38c4248893d070e002c70782db05b20b5c7308e570e8e1dac727829316151dae72e8e311cc21d1c6f2820f0016383c19c83370ce21df4096827b1cc637bc15783670ed627146ed4b0b961611544478323060124f61c3820f004a0cda248ce310016383c100849112ea2234912893ca4ff04b4107800b1c1e080490f833d06e20f0c1ee82291c4a226c3c88262a44b002c7078b69852a376a5b1c00b107e383a585c00b1c1e0a4c531484390860862531c00b1c1e25b6100893d91b2)))) (q (q (ReplayFast.packedGroup 6 0xbfc712800d1c76095473187770016383c1a8800f1cae08041bd8329117a258444f88ab0646379416a8e610d8e1aa410b4323814e016c22b826a85ff003471d82551cc61ddc0058e0f06a2003c72b8201058e0b0c1648de51c3239841bd805b0d520ca4944823084ab002c70782ff107e095217fc00f1cae003471d800b1c1e0804360865704ca38641bd83231cc20b2416a82ff1c4a379472f83cb00b6029c34987610462226c4bb88a704c60cb613e87028647003471d800f1cae1b1c3618e251cbe0c8c1e183c5042a393a191c00b1c1e08041328e190cae003471d800f1cae0dec3638e25058e379402d8231113625dc45c86c31cbe0aa432d832906924a0c9458e4e84cb0b0c16788b71c4909560078e57001a38ec12a826506f60dcc70c8301848e391a132c00f1cae003471d800b1c1e08041328e6105920b3c16a8e251c3237941e5805b014e09ac454896f113a08a2132c6a11cb9095612a8e5f05fe099473042ff801e395c0068e3b0016383c10082c9059e0b547128e191bca0c041bd805b11522e4c118426584aa397c0078e57001a38ec0058e0f04020bfc4bb88a70602389416382c31bca386402d837b046222744b7895f04c90c0610083cb05164ada17fc2551cbe003c72b895d04cb200439e871484ab003c72b800d1c76002c707820111b21a4c72e82551c9e0ad41328e2507960bfc70c82cf059a39846f280a704d6229c4bb895d10021d0c38a42ff801e395c0068e3b0d26397446c82551c9e0ad41328e250796002c707820106f608ac44d8977114e25ac6ed4265801e395c0068e3b0016383c10082c705860b243678de51c323984381805b06f61ce4267889d100225bc4af871484ab003c72b800d1c76002c7078201069209541438e25058e0b0c6f28e1900b60dec20b84ce84ab003471d800b1c1e0d240078e57078a080410e888d12ea226445282650dde389470c82c706f6252c6f242178462001c135400f8016383c100800f1c320b2c16b82e505c638c47128e611bca09fc32988a912de22444b6400f8602393c12a8e250016383c10082ff0786003c13f8e3105a20b4c6f28e61014e1b1c354868704d5003e1808e4f05fe0f6c1ec83c304aa38940068e3b0016383c100800f0f1e0d3c1a889751bde398c446821710850c0612a8e25001a38ec0058e0f06920a1c00742ff801a38ec0058e0f04d2003c1a7928c801f09540078e2484d309f42114255801a38ec0058e0f058a0b7c7188e610d52259c44c897512a222345b48e61001a38ec0058e0f04021fec1a48e4f07ae085472f92270d161b0c376821909c601141964215855e108a007c7fb111a25d40058e0f07de10744c4400d801e002c006825504d2395c10a88cf05fe1fec4468975114a002c707820105ae0b94171870b1c490bfe00692251c6109a60078e47001a38c422c82ff1c4a0b646f28ddb042a233c0058e0f001a09a471842ff801e391c0068e3108b20854467800b1c1e09fc3fd888f12ee22c418082ff0de238c43a48e6084d30a5407b87fb05fe096e191888e842b003c723800b1c1e003471883c3042a395c22c82691c4a0f7472783550526296412d4269801a38c41e1800b1c1e080413f826907c2393c12d888d12ea22943c782631c32029c37543e1801a38c40058e0f04fe0f0c10083e107be237442f87fa91bb0034718800b1c1e09fc0078e4704020d6c1ae8def1cc6236410b821910bf22344ba88a525090cce3498708842f002c7078d211a46085a134c2151cae0034718800b1c1e09fc0078e4708b20f0c1008e610d8e099445389771162217a12dc00f1c8e002c70783550ff508561e1800f1c8e002c707800d1c6208041f383d51c4a393c13f83550ff622344ba88a51372003c723800b1c1e00347188e4f06aa389413f87fb111a25d410082e50f1e3862006c00f1c8e002c707800d042a0d5446783d51c9d08560058e0f1bb600f4006820104d20f0c1f388e11c4a096c10a42698666393c4e287fb111a25d446e82691c492376162800c91b702bc31543338666108a134c8a5001a0b4c45b800b1c1e08041688267014e379212dc88d12ea2294910400d84b609a400646ef85861bbc712400d84b60f0c0078e470016383c1008d211a46236c712800d1c321e3c4ba888d0ff60d6c1ae83551bde398c72788d907c20f7c10c82178d221a2c72d8e5f009e13fc929400d91b6389412d83c3001e391c107800b1c1e080472e868504660b3c73086c704ca22a44b78891042e0d6c1ae8def001a398a46dc25b1cae0ccc0078e470016383c1ee8e4f06aa114c5ad425b84b6233c72b800f0666391c22d8b5a84b7002c707800f04b60b0c58548cf801e391c0058e0f06b60d746f78e631083083c4db43ef8d8e0fba385ce611bca194e363841e878f083c19b43338ca638641668de50666389405386531c321c2c72782cb078d1fee0058e0f040221021e3c27d0016383c1008e57078e098c3fd88a48e170ccc712827d0016383c10082b51cbe376c34586c5007a4a4c13346538666389413e800f1c8e002c707870b05a23794053805b083a0d6c1ae83551bde398c727877d24fd107602d82010ca608b43288657042e107420f46538402226444d897512ee223445382170ca6107a385c00b1c1e09f41008e5706ee1c2c727835511b625d4446884191b2) (ReplayFast.packedGroup 6 0x2482482c97b120918364c1860c91a3260c46848e391c6258a493c8e3129d23ee47188fa922324ac4884869925621a242cc92b10b11ea64b087a890eb258443a483d92ea20f2492c97512b5219e4ba88668f5325c43d4465f9282197a491c9430cbd1836493860c924324a430645bf924616fa440c9210b7d213649285be835722040d54011909a0042422c84500214b1e353822f840608ba962c15b03b7191c0ed52c38bd6193e320864ea53f009419e45a38be218ec2d1526f835a07e40af81f0a457191c9154e318bf638c219bc20f066d0c8e2c283228d1b010c3464653840a194a421c64d1085497e326925ea4831a6c937521f841e4a7a71dc64b248112262358488891f11ac24747838b121e0a1fac20d07e904ce2c581328b5716142d545a58b0a16922d4c5850b51138623784e0891711ac245448d88d61232295c6490a55129623684a484f7083413d452d8c9214b2294c6490a5114be324852e8a63192429848138c96204a405c64b1015203e325880e9c1f002c707400d801a38ea19ec20f06790cfe107833e8677083c19d4339841e0ce28d4c20f243d07d632681f4961719348d441ef8c9a07ba0f8c64d03e107ce32681f2901b192c40648118c96204221fc43f1615233e3d988cea533083494c52378c9a48da959d2b30fa94b060258502a57b18cc5c452b782d611240fbc64d03ed4ace3d88b6a913b193444e5221a44205ea48dc64b12354ab60aa8159161a22a45b552ab89361772952c7cd0f0a0e8422b927f827e2d6a2d3c63f03990c0631e8585074217ac94285a706020c8c5be847109064a9403884bd02fe054c0aa927f0bb94a963c985730c7a26c44da9295099a2dfc2e8849d0936134c29b924b082e13bc36d8766a50b26c44da8135029e05240bd815302aa2c3432681fb10864a12951c1d90c121452948d29516fe1334265856f08e24a445be5295893215a4266529396fa2dfc948c6e109a613ba946c01f02a14a2e5b58159065317ac320817f122e0ca246ec15511b94a262fb87cca50b06dc01748a98c9611344544de5827e3792941ce5d170d4a0631e814f039949fe3268b0ca4eb192424c85dca4db1eb4930c8191715494e1af83672189490e2f9923390322e2c914c7ad0fa9489e4698884a44b1eb444c41b78c9a06da6d6c58f1b5948860ac8b6a9cc324244bf4e5f8f0a0eda06cc82f1709034e06980d9005d39765c48e5b90562e0a480c64702aa076a445c973120120fe445883f08cd395e43d81769c631ec41de87d49c4b192c392880b0bae038c4a842558c9a113412a4e19830223f26f7c64d01de490a2c9c5830b2537963c584569bb71ec41de87d09a471eb43e84d218a9e15542a18b7d16f649145bf484b802224ac4254bdd82aa05ea5b4c5730edd25b63238439245109963258264923714cc2a2855116fe25b45be48df8932237a484c937123521b6477886c8303260c4844177830216cc0bb4b6390f623a25afc5b30b620e0a2d1c5850b452d662c28300962b192c3d6880c961719340b581b903ed0e5e26b862a872b0e542ed839694c7055422b4a59811e020c01749b9835226e24e2c585254926e61c083d11192234e4bd88d2936f160c2398590918f260c463472d8e5a262248fc983123e16fa4c4c7b30f6e19ea4c3c585254526064c3890f92ca243a4bcc07702fd25b6392849909ae14a24b5c7a3074e48ca4b3c5890c55257e072802e92a315ac297494b8b7605e249fc07702f124f6239907a9277179c2ab864e926b221c1c088cb92e6232a48bc93110f725cc43d49158f5e1eac33d48ff829200ba470c5bf10ee260c48f48df8e4a14a2441c1590866237242fc85f110523762f586410352068c0ed48d98fce1f9433d48cf8b121f943c148bd8b0a18ec2d348bb8b0a169a2d1c47f0b4522e631f856509ae140a45bc15b0dd522ae830845f208922a60b5889c914f16142d148a5926e24d219bc12d066d068e0d1817a913f0554375489d83f646a244cc64b089e1c9c40848918e5a1cc433d487d8e321c7c33d485f930624b2421c16924c106de0db80d303dd1fee1d787fa88af17942c18456907f24dc47647fb8b0617940aa813f02f621dc43c898312f6220c48a81db0c0216523e7c5f70fa91e3e4c189808eef05fc1ab817884cb1104132470b83521f7c323815b063e10cc1e888d312f622140ed46f18296051c01746ef92f625e2375c647085206a40ed46b1863e0db2357c4b90d1724544bd88fe8cb70c7c1e844cf92e6245a22bc59502f6107648a897b10f106760af819c882f16143ca924f0cf50fbe49b888a87c301c408543d99106260c47243c98be61f42194c5eb0c9d08660228218864717c431e85a4860318ec23f85a485ff01ec44c897510a50b0e35886af0bb909963f482558f722032098c6810f821ada007c6710cea04c419e40058016383c0028e3116d2003a118c93710f9003e0058e0f000a38c40078e57040239743428231116625bc4488842846311741e442178d321f3a002c00f1cae003471d800b1c1e080412a8e6306a21a3c3bb82170796389416382c30592379470c8e6100b60dec35482311132226c4ba8977111a22e419580050435085e0068e3b04aa398c3bb800b1c1e0d440078e5704020bfc71282171c320b341328de5014e09ac454896f11760ca41b98300842f)) (q (ReplayFast.packedGroup 6 0x15a426541a5958217ac4bd83bb09f22e045b5887702b249dc0d2897282e72e0c09a8b87019a26c44da8975170217cc0b980850122026c707417382e62d6c1a281350be618f445d8793158205d4066897324e237e20b9cac1171218cc0b98329255a49820b9cac10bd604d44ba8b81171218cc327892d24ee2d6c066817312e606cc0d28b7308462dac20483bb20bd25ce31e80cd0399212e0a9815524be2c320d2c1a5036606b45b98b0d0866076a3d4cac112e6212c3d48b869097494c0668f7710962e044b980f3158226c44d7814f16b60e945b587b124ae1e542d088f720f640541a183550432011482c906f112a4a5c4319035250e3a8292bc5f307421f4a23ac5f3063a11d43e95253958225cc3d480cd158225cc0ba81351c06026c048808510962e044d889b5170e17cc707c63d2496169445d85a7127b1a64246484b97062b042f5893d1c1e25cc317864f125e1afc4254e0f9706494c5c3400d801a0d0c7075253927a18bc56085eb12e60e84327892f0d7e48c672f8594927b16344b980cd158226c44da813502ea380c04280910136492c5bd85a7127948b626b85288f3f125428c47998f3e19943cc493d96fa122c49e425ba43a096c184522189a614525dec6090a2925ce94189731705260e0b2813292e725cc5c4497b96b62b042f5862f027e193c48b84f892e72b04066906507762dac0ac8b5b0bd626c44da86330c9e24c443d817b026a04fc5c0863d0be622ec3c98795105e20645c28b8b063a21f43b74953883a05e24a7c2330739248e4158b8690971f0c2ca47a987662d6a3bac0510d3a23da388d2bd2585033606692828e1f134c289465f92ea2e022b4c5d70fa513e656083a10776488223bc5d70fa911d63ca88f704bd0e5623f84c886f310742c9423b84660e52089c4f70c55033656081fb161a2e0c0aa85eb019a046411d8b810226253a11dc0cd023604645608b830bd618f42f9823b16fa18c4961893110f60de42d2928517120e84921437995822df431892c3125e2414496818108e20de45bd8b89105e2e142b58b7f092a134c28984ef0e1a1b6c3b443798be615cc25d8b8525222e2211dc0cd034e2e0a089cac10bd62e0431792c3125a24bc49886bf10f6069c5be823b0226260c5bd4113830249dc2c18ac102aa191c3de80f3136626bc25385730ad217dc2658b8516fe124c2698951123e144c02b80cb12e6164c2ca817b08ea11dc3ba811284772e04560847112f5069e2b880d882271c44389870f0cbe1ea449183791096069c48040cd95822e0c2f581fb161a055406689530c7a17cc5ad811316fa18c49618329126221ec0bc813506b622ec2d28e0f0f2a012c04d848c82272b045c185f309f218f42f589b1136a044c08780850122026c11d85a512ef140c0a484db005d13e62f5888b126225da11dc47116f613e425a8507092a135c5bf4113970607ec5868113063a08ea4a9cac1170617ac0fd8b0d02aa2e044a7c62f258624c443d927f02f10c064228860819b2b045c185eb03f62c3403884a9063a03345c0863d0be608ec5be8631258624b44978931120a21ec180894f114e16943ca814f250a23dc1d0825e929f2dec2f9863d063a2b040aa89b1136a4aec4a9825f16fe0e8494288bb0d321e4c3b8894f0edd0c062f984cd0bae0c043e7423b8be618f44d889b5177a229c2d285030f261e540a7814909b2136c47b867b005e08ec12c4bbd823e2b042f5815508fe2dec5de892d12ed2ef64a980e316fd033656085eb019912a606c8b8282272e0c56085eb170a25dc49684a916f607ec58681550226254c45c8b7e92ef4af4327411397062e142548b7b158207ec5868155136226d4496895316fe18f426b85070c92121424385850e06044c365811f09fe03749254953830249dc24a8976895317cc56084c908fe2df431892c3125e24144a98b88819b18bc961892d125e49dc0c086bf019a2dec2548b7d130711cc4bdd27f0b2512a656080cd16f601c40aa89750b2611c425488b916fe25de4a880c70622047a4bad27f158103360388ac102aa03cc4d989af094e17dc94a84cd09922dfc249847112a2164c06580cd12e700d409c807b125621524b8c499098925be296872524c113e65bd847100961a5425a848d0926125427c852b16fd2596023804b0b49258e03185dc837b121445341138c76135c08985070a0614b424281bc81b303645c449618d261a543e685d7098916a602685a882cf059c017495b89de144c0c0890292a7132494a847108fe4a4a20bc793082d254632192a2929f1b2493349438c9a495a3fdc6470ff5149e148852692830e8c916493b8bca48c249bc36524a5237e2b388de91df19244a846918c8224ea10cc6910431107e101841e83bb191c0ee4229840608a2197c207065d0cae103832a845b080c116422b840608aa133c20504cd098e102826284d70814135447988d211e223dc46908f511f6234847c843b080410e45158c8614522cac5830b2916462c1859083c3191c0f041d98c8e07620efc64703bd200e32288028a37190c28d45198c861462289c6430a25145e32185168437080410d48c591de2312426c937109921164b7884490af25bc42b492b92ee2ef2479c97711e5223e4bb888e925325dc4a9490792ca241a435c96510d522064b98880918325cc460492192f6) (q (ReplayFast.packedGroup 6 0x4bc648488c28d63102435852ef8f2222c26efce671bbe040479d44838932159c26643238906053c19152ed90be4af2975c5f709894b7e0ac878d25bd4ba62b8811ea5cf005404f41798bc605e2972c0ef0a614b8e291857c96bb1b3c5ae52e1961a146296fc3a508ad4b760bd891725794b6e34c879aa5b304fc96bc3a502f54b5639492d38ac614b2968c46f0c554b3e3938810a59b1c9c71d52bd8c5e193a959c7250a514ab623991eca54b49dc38852a38bb607da94ac7e50f394a4e46c880aa523055409f83a502f6115c43b860124ee25b2945c23304ad4a1e34986c90cf54a16119825c8dcf03243738516a50709dc1fc527f81920762395c72f0e5619ea936c695091913d625285dc82e716440b984f4a4cf1f7c306526188e214223d4c7a903b1495e3358796a4a71a6424452438ef61e5a91fc7e9102548ce24c8528a46305840cd506f811205844bd4e5d89a618325c5c5710a0d1e0e3d587829713171c2ed819a970f1a642474b838192077203acb8300ea2e244158819170e2e145c54e5b892a1c3a5c2c7ad170317ec1df87d496ff0efc1db4b7d891e1a542834b7b83ee2d6e07280eb005d2b063e2906694b7158c91f49b5877e025c0cc49b38f5a202a4d7c4d70a6125ee2fd83bf033d254e34e869e9297154432749458e1a2042491c5db0341213e487893290971f742ca48458b261f7635f892f0c9d1ea62dd85148e2310cc0d492c48dcf18240ec46af893215ea32fc06104ad13e62eb8530895311340f840cd88e618d4357859280eb2e2403a84a9170a2e0c06687a914b512a60668a5b0ab62e0a03acac100ea17ac5c140759712197c5c080751706248c319864f126221ec2548ac080eb2e245c189231712197c5c08ac1019a296c03b8b7b170618cc327893110f617c40388075026a13e44bd85a1076d01d603a863d039a075436ec1b30845197e5c48b830c6e193c49786bf1582125c5ad4641827e254c24b44f1911612d225cc4b9096e163c4a544978c6e04fc3c6859480eb01d45c441a582d61ee4226839880eb2e0c24b8b810c66248c560807516f617b40d285330c9e24c443d80cd14b601dc254c5f30cbe2d6c38887d4892f125c72d8b86892f2e0c31b8ac100ea2dec2f681a50a66193c498927f136906ae312850880eb2e0c5c4892300ea18f45c0884b171101d65c48b8312462e2425481a517062b042f585330ada2df4318864f126221ec4978905125a03340ff81ad03ae19042b38b7f14b626cc4d7884b17022d6c24b807509f2490a03ac07509a604d409b832308e213c427780b50dce1b740e9884f0355125e2fb84a9034a2e0c56085eb0a6615b45be86310c9e24c443d891b0cbe4aca0d5c18100e603d442280110a2a06ac2da84970c1a1f744a2484b8bee12a40d28b830ada2df4318926d1095383e025809e936b2b042f2887b099e13e4918484b958226d43ea8159109537e602e809e9a4303244a84447888e2dce3f4880c96d7203440584250e1a077c28b8b0d921e22224dacac1254a1f524d8c13f08ad1c463d8871092f713e44bbc477099525d620e817692e7136433d496f8892253a47fc047013d1a2e25c868b0b21212e1dd8b6a8a4b493c29284e08e23246c5b541a597062e244918b83171218cc56080cd14b606945be855110962e042f987110c662b042f580cd14b61544327892f120a24b40c088ff0cbe48ca48dc159074a05fa47fc0cd14b601c426484cd08e2124c24c8b7f09a613c407a8514909718cc56085eb019a296c5be85510c9e24bc35f897b10962dec2398e5f0b21212e0668a5b16fa15444bd8ac10bee18cc2f5864f125e1afc1db87850b2211c423b84c4834b12a45c18b89019a296c0d287a98aae2dec48d9260834b2e0c5c481a512450e5626d8502834b03340d28b8117062e243198ac114b626c44da83950e232dec03b92430cbf2b041d083bb25150e562f9863f08fe0e545ac8095011a25da0d2cb831712069449145a7892a14520d2c97b0c662b042f5864f125e1afc0d283b68ad3012c24541a78d261c0a0d2c78524fe16520b3c4d90c55035e0b68166819b4a0c5c480cd1706069c5c2831d0a6626c44da81a50ad20214048809b16f614f42a48b7f16fa135c31f88b92496141c09081cd0df2035c47f848e8ad303340d38b85063a14cc09141a78aaa150c5bd847516fd06965c18633019a14cc0d28b7f034e2e1423a8b7b0a922df426b8569021e25ba2b4cb830c6606945bf80cd034e2e1418e80cd0a66038c08f41a79a42155408781a716f511d604d81a78bee4a520d2cac10bd60334299853d0a6e2dec5be809b0bee1324266839508e2175c5c081a50b26247442884f90f9d069604d80cd0a660e5432f417988e6164c2778173920e246206cc165005d033672e8b83170e05cc56087a90e2224c443d85eb019a03640388111109605e206cc1a5158217ac0d38b810e2224c443d84f9029e2b045ad85eb0e2224c443d9285074a2dac3d8847501b1069e56085eb0c5e25ec327892f0d7e16542c9878508e215a45bd847316fa069c3d441a5819a26c44da81a5010a024404d924b16f607342d3863d16fa2e0424584731ee9069606681a5170225cc5c48b5b03662dcc21184091ee106960d28ac10bd61ea4317864f125e1afc2ca85930f0a11c42b48b7b08e6069c5be45698bee) (ReplayFast.packedGroup 6 0x8341fd52b580b64ad2935c20324d501be11a806ea6874d0435b4da5894e4d0a69dcda51a6634ec1498d2a9b4b36946b982991aed369614a829f1b4950265d088271759501e0d48900a80b24944a35403912a216403c540190b222529dbc283276d2e362768b8ca7ff344c4138d04a7fb280c9fdc9ff27f320644f753f780c2017417753f59036342a9f9c64b0c9a275c50184371345350e0648d42a7c7192c32693e327e64f7c9eed3dd16694fce9f1864b0c9a2c8c60893f1886e2ffa293c6890a4d4f5632593f127aa34544138d08a7e3192c64f8c91103e326a9f6ca8910322a029e6c64b27e24fb49e688331a0d4fb6325883127d94fc640b881b27994fbe36186eca7db20bc64953eb80ae01ea9f4c0f501754f9e07a805700f14f9691d93cea7c719349f18b21886210bc2158b20a7c7192c32693e3180a10a459253e38c961934213842d16554f8644a886301754f7e21c8435164d4f2e02c93caa7bb10cc61b53db8eb20c0a9ecc83b104a20c468653d780b208ba9eac64b10424f4e41c882d1a19099e3638266a7a31d1c35086b8a79f016c9e553cd8c96326464b881919194f2e354822ca7931bdc33d53c780b64f16353822ca78724b495ec5e125794f0611693bf8d724ef649388a2a777017407853b98bf61f521bfc35706b6436a1bec37f0b7a0df20c2c18526214a8601f8479254202f29a1c6a126854ede05292eea6871a149a193b5807a48729d9d2bb091a012c12f53b189824aea977c6c706064bbc13353af80b64eba1c6c303071a02fa9d7c6a7256b0c0c95a822c8ca3194432b86eca75b23ec42d4fc3a75a3f0c1b090b8a75b0d2c1a48f86a753125429e8514a3334ea47ec90c9069e4662656ccad194a14f466353ab86b60d1485453a9a7523f2c1ad90bea7530d0c1a28f8ea74f4e9c1ad834521814e9e866834f233532862a78ca0a74b14e429f8ca29943150c2aa8ca0995b14dc2a48caca3af1b243804ff99ff2439c1ad91d69fcb1c8424f85288a0318ec26b85630df2121428040e781ce491a0b9c5e302e510ee13e8fe51fee0adc7c7843b1d0d4e8e34987cc825704ac054802ea74318fc0e9539f909e144a9cec14d273718f40e653999dce42b41519174a72f04642815395829a16929c9d0b7053e3bca859d0b3227e435c13f9172a16742cc1408293214542ce859828722414e469c890d71e2a0a548b95391a7223bbc1498ebca7230a7c14c90b2a1374e4484d8ed705163ad284dc29121354e4678b90d9051245029c7d38f051a0a7c852538f9dbe0a1c75f538da23a42bc143916ca7170104022803d1d094e263ab86b89097178442553878f8e3c0a976c5e125d94e1686a8f13052a45c284dc2a321354e0e1418ef4918b2474462836ea70343fc1bd917ca6ff41841a19010a12f425c9bf828b05123bfa9bfd0c105223ac284bd12d212e0a8c7694fd1a6fe3f44861835f1f093f461ae835b1fa14dfe8cf8fc306ce42e29bed37d1d6209fc771537d85120a0c854537b9da6445c14a9096a6f3145c9bbc5ff0c9d4dd678d87c11e294dce40788110f6e23629b8c7710a461da29b7c20b041209629b6c04d00a216929b5c63d114d4da6392856b0edd4d9e212870d1c754d162b19344a6cb18cc3188be08c07222448788870c8e032424a88810c0614529b1c7351c754d860d981d0a6bf1df49a8c6930f2d257e19c87810efe20320b4d33926a22c2c0d681f3029e05a44af535d8f2e1a642d2535b846e1aca297c52f0a5a176431381f696b317c45ac53598d9a13820eac63d029e07529abc1ad03a1034e99c80d2824b492c09240d381a6495699c81f503e605a492a5355931220429a9c0d501b600ba9a8c63d035a07329a7c1b1035e4d360488085005d072e0e5861703a94d2e2b78122a6932364396c80d0e5a203a97fc55725fd4d1e2b393458e4a1dba9a1c6b92683249c44b533f837207ca99ec5c90bb2132a06ec4a101ba14aa98cc6710f35415604d93189ee341547b8834f0696403a82acf6d20aa0d84805470b88121c2a99dc5730245260e0da8982a6730594585425b8d0a096a99bc29505463ef299ac6b900f64cce42c894ca663148c2bd532189a6145a4b5c96b26421c4298fc13f263d4cbe312880e81b305a406c532d81be07ca995c3491f8d4ca6393876892d7056c4b55327827e098a992c1af09c218aa991c1af078d4c861f788cca5c34b840f041cf835e073a0b9c63508e605ca7b8cf7106923d9a4b5c43312d54c7e31b84568347056c0d192c4a63b09ec17092f18fce204a1b6c59525e20db298dcef305124492430d29b10c11ac697886b0a63315cc26453178f121e1c5f35315a62a4c6498b911b053e3b4298cc27f052a0a4c76b5317850e0a247735315a62a42b4757828d21294c5698a8ead0532426a98ac28305023ad2989c27f052a3b82988c12902dd4c3e8bc8ef3051a4492946c01325194c36026930b8d3623da984c31f0866415a983c015004a0542531c62f14c54c160aa81a312014c0e027869ea603159c3b752ff80ee0ca297ec6350b294be6317859495e717842f285e315e54bde34d879aa5eb4be497a834d25ed4bee0ac817aa5f341d497c905ca5bf11cc2c9497d8efa46a2267c4cf12fa1ff2131c63725bd029e0538262a5f30d2480e52f786c6402a97ad05506a2403a979c26d07f1))))) (q (q (q (ReplayFast.packedGroup 6 0x15c40904b8383522e0aa8cc09b0245396e29a8e5aaa2f2244a75551584661ee4225839caa2711fc4995231a51a23fa52cc401189d06c6a0b85f5029a24cc0d881af090e00bc52c9230aa23172c315550f88fe17c43b58087098d127623f8b59072a1272a86c099061a4d2a278c4f112611276191849d2909542e21195098dfa141a9cfc4950a7a4e7a563c72729d508f63dc823c876b055498f43b18ae61dc21d5c3ab07620ed456352218a6e4882a83c31704b2047416c82baa7e310e49f854ff813a120a98bd4ff262e2fcaa82c7bb2555540621081d289131a54244408b8bf207f40a68323011624cc2359500aa0710840e55501a496505aa7fd3170f1633d2a7ec23304b153ee36c84e0a9f349643154b0d8192134c31c8647035210a43ef81dd161a22142db8920a9ef47b42768f12a9b7173440552cd888a4b325f4d4db17d22fe23b5c46d0ed50ece1d983ad175d53d634a84c4a9e7211c42a54f188e6311aa77c7b908964b3aa76c55301721b94279548184660c4ca404b0d8c8e2c32a75c7b910152c3626980c90a762c340ec85b5124222123edc7db0fbe30daa74c4d301010bfe935805905fd487e30a921ea9cf189c0e9493586360af20d1c15503464b141a58934a9cb0c5c15c491981361332387c513121e2462306c4d3030218342da870ea9c7538c617843118a1538e21484371925538634d9242a9bf048c291811ca43f18a40e94239803e08e40b6921f073d495e3309256893b035c24e54dda39a0d848674fc39f8643148ca834f1fa5536e5f4878b19f549e63309278a9b351dc37854d781c615d299dc0992675254e0288952a9ab1d7c40554d3809a527aa68c6630cca1fbaa67c12d067953361328c4e8faf1b9417d80b91de1127624e87d6a9971b3c13d54c98412083415c54c7a2c20d2c8a754c58b8e17241cd423d847a0e7aa61c69d244553060d987e907f152fe0268150a97b171c2e48398a9771dec3f754b98cc619c43cb5351a9464d42a5bd0671ef605d470351e1a2ce47743a391e0a96b055493f54b3a74e3f747c994b186863f3aa57c72f0af552b63dc8810a9571f7c3ed8c50a953170c31554a78efa5222a52c6930d2a16aaa51c6650ce21c02933c64724cd528602e80d52909527e34b88f6a93b038c92e549b8c7a521e4e294868943128429854998c7a18aaa4bc63d26bb4d744c3549581da00ba32fc65f04bd515e2b39456a927126c35954918dea19ea32fc65f013d523e37480b909e5517e2b3945ea91b14dc63d46af89961abc26453038d2a4c0aa45c0e305e5522634d8796893314b429884990afd4bc68eb92f10e012fa63c3878917d1521e95d85aaa8b3152454854198bea5162602c5c70b925062595c1b308420742590c42d08523012215cb2108562caa586c4d30192076458685149bcb18d46f254858292053c0175483880210142018b66a9031c9c22582f2a8ff11143f49478a8fb51f43c48787178d51f65e7878b191151ee185823301ae09bc175547983661084979547783620742a3ac27b0cc623daa39c46d0b0e1772992c0250b164c92a38c2cf0596204aa37c9330bea24f4a2c48c5918a4bf288fd11f053a0a0c8a3511fa3020a4488f546d82ba04ca037c49d00dd51ae30a8629039913760d884dd016551a67458e75052e39eaa33c20f04160e6aa32c5cd0b120cf41cd442b885210aaa31c5f9013a066aa30c5530a9e14e454f40818b0618d4490407f80fe0004040545f8e5248ca933c1a924cd517622587b902c60ee44a7545b935226ac017408b82c2022c0cd5459829a261a99fc443267d4c663319318a8af1ca492e54558f721ecc19d545382d611240fa52df82d611245854b258c6a4b7a215c42708562c92a28c31101b6021408e541783fa4e7298fc78d263d4c76055931c8c83179432040cd8bc603329efc42f27bd32b66508caca74b150c9d2484b8c5e212a1bfc35f06fd2e2e31f8b8a92770e9449d48ab8c9622aa46fc699282d061602f818481cf137407343958c7e0e52254c16b0951125e2f284968433192c46f42018402086294bc20f252d21162f0862f1089210e0fd8842a89f1edc3d988d910fa203a3ebc5850fad513629e944b892a144a292c62b015a14920cec1f90339256e269895aa8935124419882b13ed51264ff8839146d22ae2c3846d0bf61eb42ee44559156114c22a9040a88f472478184ed23854cb60fd81ad265951162988574a88718fc0e8544188d611bc31f85710a0550fe8fa920309da3c6aa1ec5f326d550ee31f9214926718f4499521588d611bc2845213a426460c3a09214a87315bc28154379fa23f7c1a18f94a86b01c408e54318ae650c2a19c21121360a849c7539587d618aa976c7b925d92e0e21b8b82926717d49ca4907920e24caa18c46b08da02642fc84c6a55b14d4956542f9dca3c2c1428ed4a85b11bc23692b2a5d711ac23692eaa843508441d882f13fe19eaa15c5f3285318f42d254278be61692a12c5fb0b0e11b43d892ed82c617720edd2ed03b55086a10867aa84706cc315542193de20c4514541f9eda0d447b3541da3ae1c04365880a92e3159c4b8541b8e1a1da2a0cc233087a0e72a0bc5a1091d0f3e2228b72879b0f3c30583cca82b1c8c38e867aa82708cc1cd5411903231faa07c5d30b861f52a06cd031a1e2064688540b841e) (ReplayFast.packedGroup 6 0x20bc419808712a22baa043c26304ca021c419882f2ace25446429327181525469668263903220cc5788155010e20644199567064a556c645931f027e098c1d08c110f623014a934087906620bc0438951259a2baa4a8c087103220cc578476b8be615b423f876a8a03151406485e70d221254496886f03022542043c833064a021c9669569093b1eb41e74087903218cc419882f036618fc19280872a96553464c955b140214042b885f30f623204a939379093a319aa93c3a10fa9021e40c8633106620bcab381b30c7e552caa68c99140230442b88501074a32049bc8c672a4e2d6423f84c909b6021a9bcc5eb02aa14f424a864f065224b403892770302254418e9378a47f111491f55858e4e26caac1c69b0f3954861dd9520ab030a7475a557f8f5e1f523b5c4c5072a1daaabec12d297d55ee1ea839caaf31a4c3ce430d84da0c3415e4f4f8f0a0e84a904e719ce204047a755778b16162419d5567aace55c6ab8883b2aeb20cc5fc557380924c2aab8d567104e20cc9668bfcaadf1eb43e64b8b9172135c1d9884f0d2a2e2a24ed5270c321272ab3d5672adb2f2c4178bceaad72bbc4178aeaaad3326c4178c94aacf4b34ab14823993a208c64a5565aaca327c4178c98aacb208c40c8c96aac72f4440c8bceaabf2064577555b993a555e40c8c9aaa97075c0ff553b8a8a49dc0c0951110021b9a250c4d7094133b6676881919d55496a92954b18c154962aa9556aa431ec460287d2917b17cc45e471b9b4e18aa1d9c7ed0e360ecaa88c18124ee03245dec1df03ba16ec5de522d82aa077a1d9c64909ae158ca88922c874f0ecc56483a715ad2b1e3f48ac6aa0317241cf52d18b0e4b427f2c7251fc9021e0439484a9f3492c31554958a8a317253cd49514f2156c6304407880e30d2a4ac5570aaa2a0aa2fc6990a114f5607185652753135c2965379818e047a9bbc1b32a014d9e3178590a68b135ca888530a5a708fc1764fe589ae4b4a280c5850c92135c2b18fe50a010e5e3248396a5ab121c2d24a5b8c92135c2b18fe514b61be437983aca567135c96a523381d252528d4c63f0c4e1422712c8f312911b9e2a286e69bcb4b040e9456189ae15849194967888a1cb24a5c077021521be4449277121e24b49bb8514909f19247f283ac8a2f202c406870d084a13540ee86010c12193c42785168f531514318864f125a49dc0c087a8864b20e441a882b064a325a2f4c63112950c9640f883910560c9464f45018a0253e21d6c67b24b2259a1c0c6010c9d0c961c08265064a20e441585e90f7a075c54381ff2892303c0ad83ad18e618c42a8864f125a21bc63f87252a750eb63f4864b036618fc1d68c7f09ae544425543ad8c7e0994607815b13f61fa432581b30a8a0324437892d075a193c64485ff0b0a24cc5b5862b090a557a437c0c924ee06040ef93670dcd1ea626980c90f511e8e31285308a1f18fca9244d989ae517a26ac88924ee243c49693788957135c2b192b2870320e44158c351056207c41c8c9f070253bc60743ad8c5e4af4348854518ca31fc26b8218870320ac41c896b179d0c9640f8839106a20ac3de81fd2ab6512457793d513f6325c64f8c0f075a3794639863f0ae20c940d987e90702161431584d90956262437c84850a0912ae415881f10720f3c64f4381905620e46448bcf28fa5572192c839105620d464b8571181e1e8c57783ad2a42207c64f89f913fa17a461a896b0e2210cc4418887111204d443d88cb121e05fc1c0838300e200d41928059095632240a28b5910de319441e831d268a047c63f80c709aa4ea2255c5e9105620e45778c0f075a548461a8711110e21ec0bf87a3086622140d48835192e15c440f8c9f0f7a512432385830c5e076c440850f0956319448c95329bcb556c41581fd1072303c40f8c9f106a325c3de8aef1bca38941e785c70f66525c0e187b30fd218f40d981d3235211141fb4e258c6230d43889277125a38949614de5aab620e44158c0f03fa2bbc1d69521191237945e755618ad64acaaafc4d913111efe18a93288a1f160c35f85710c7e27ec3ec86250fce1f944908b8b0a061be4238867b0b223f943df8c7f0a1e2202a73d4e70a05557609f8a62aab7207c41c882b193e20e441a882b29de325a712c5490a6e319463f8e250c4a0862aa5c5552a95556618893530239035606a86f0aaaf150c62e55558c4e0732aa9c70d05dd131e02784c6a91b153ca465551919e21f2491c5c71245513ea27880caa9f15542a78c5aaa9b51044f9554b8a7a31eaaa4c6950d3d551e0d9940a91bf013c46f5545854641324aec8e3114524f62d2893d117524a6494895c90bf217ca03554382b610b40ef5541823a048c06385330a292c862188b20847b114c22c904282db05b411e49c5a90a2712835c45520d554fe071872911dd54f637e831b058112d624a8535096954ee2228e3aaa7314e463c55378d2a1a4c45355358d2a1c0aa99c727101524662eb85c7123154c63348702aa5f025ca9743f58d9e0fd2a97c31d02454b0631f86272582492aa96c62703a1230646088d4aa571b6ca178291053a4462a94c8d110ed48f60aa923d03b1549e2b7952588fe140aa91c5371855489e91383d2aa4305540ad8adcaa3f00dc10d54f1987253c461f4b7d96fa140aa8ec5710a094a9e95386ecaa37)) (q (ReplayFast.packedGroup 6 0x182c28d8981100513562a2865d09aa0e064968380816b11a444d88a111e624ac42c8479016a01ea5b5c017002a0f74155827b0ce20cf2576c0330cfe13b44a7c4b108f121be156949e890703cc53c8c5f0ab232321decfd31fbe0d8c7c343b3835210a40ee41d990de0c944a88e3103b221bcab28563010e303419283b312a217ec0eb8451129e1c4421988850d7e0ef44a29513164225c42418471032a397c69043bd929e155c34892bd0c662c84a0c8793179e0ce457643b383b224b493b886f076630dc0d48711077a2daca2e8c43981620bc60744a181da12825b5c7ad0e4a3f9440880c7084a07721dec86f076624b493b8c37077a076226bc1630f622daa1dec711035255944a781630f620ef426b494f9822206460744d789ae158c394852d018e0774212894e986f21bc1d98b85186d30ee618882f186930de0438c0d986e206461a43b3925a49dc0ec8087064a30cc3888c0d07662e0e3dc8735089620421d9c32512a107661d9886f03b214cc2a285571706209c4198c3b0f5a17ec5098919142a32bc3e78195099a1324a99849b1e9d30ee2a28cee98270e8c2334b83810e30ac7188c07178a1c2c63f4b6b877a519a389c8d92a2d07661d981d9170a21ba0ecc86f03b21c4c95e8b83104e3374a898cef16d632c25c1cc772a2631fc5b58c5c8e2721bc0ec83b3125a49dc38987111706209c7188c12970749dc3888e31180d1c4e04381d91856209c62146038c0610dc2148c808c0730ac2188c428a2f30dc3898c3083b3032443783b303b24af428b8603070214044a2951316432c8441388331a012c8664488191915251664c88191066319a301c437085210cc3018c108a2f076443783b31c624af406480870a2e0e0428089452a263124616881b188d251661d881919310e060ef81dd0b660e020ecc0c910de0ecc49692772a2210944a281a90e222e0c21481d91822054c3d883bd129d25164969511076621bc04385170c070ef43d8842502c6253a28bcb2127e230da26ac88909aa243c2d7851887670c941d985450a2d0ece19283b30a2f31f44198cea8767315c0d4886f064a0324301951103ba24b428092bd0a2e20cc1d9460398ae180c43783250852326c3198945257a1a4428b4945885210cc60687b9084a032449692770302473c2dd89450a31315e0438325186620cc62a460390de021c1928c5719da15143014ced864a33b2301c325252249ec49692bd0a02180c413851698af315c4138c3292a3556c4198950a4f703240d48b8324f60772948d2771706544493dc4291939473e0d481d90dd649ea7a7c48111b106f63ca85f3037901be046806e88572c8421549618bee2582723c5e125f134862f09366964b178c59244b98bda12e2092c1d502491a2e2f1868a99ff17949484cfdaa6a140a660c69325292dae319869089f313e44084a5b893e14c24b6c76f09f61da2280c5e70aae0324280486f81e6552a427c77d0f3911de2e284768dcf151432e93c28c0733fca898cc08bff0fdc16e83fa8a2f321ca898c62892720ec55943e18fd226ca043c087064a0f8424e85ff106655a21f0d2cd010d098e40684250192151428b85b30b5e2dac30492e0810f021c1318087106655921d9ccfd2a2632fa043c08703fa0c941f08493147628f455c8d15076633bc3018e311849180e2a280c9193e056c21681df0cba24b495e8d012a2632642f38501892a21ba249c3e1010e124c280896d104e27fc1d98c7e8a030f84192895089270f8404381fd064a25444138a87092638c460744938a8a0324413815b0f4a10e40ef953b125a4af464495131932179c30143e1810e07f419286331066206464e8a03151228041d98c8107c2056c7188c10876706cc31f84d70ac60ecc52d884f0d322dfa1f0c5fb019215142808c670ada544c64592bd125a24e493b818110da1b9c690870d09261dbc26682f507c119762a295108b4b06cc21093a082f71bf4136830f0cb9021e2d2817b010e0c9424e85fe9987126c2624b8b99f620ec644491999ce20ec63f45ffaad220ec68745a5a59a05ea243c33502a105ee0bd80871612209c577417b810e05ec1314485874a5572131d565104e20ec689417f827e212a0bdc0872ace0c944a8817f0f6205ec64c85f704c61f3c3e683a10f0a557448c417b82fe075c0ff808712da121c1928951288217ac0aa95670c7e05ec64f8cef075e14f42428d01027e4b72242c5f3288215c431f85a5038612122d2c43d0776473a0bdc7b1104e31fc29e85a5191204fc4258f4f02f516962f9952702f604d4242c5a5117a12143c98571062a50543b7417b8a7a17ac0aa817b10ee21ec0c08931258618042ff9305100251320bfc325010e25440eb81ff0ae2559c602817f193218143c2955d04c6246664488271a01098e13181c316b118162fb89190f9905fe4b684870c0a05fa243d4410ae206cc31f8b8a82ff30142b885eb02aa18fc5ee817f026a04fc03893771986209c2438d00998715c46448487917a509c18e84870ede047c98582e704b125b64fd88271475181643d893110ee49dc3028c9f184a33bc915853d0c024b0a302d2770bd60554323882718fe303c24a87a512da181448f4c9998ca209c6614c05875e0e9460749519936209c68a476b801a391a131c1b30ada2d64191850f02921894a05876a810f) (q (ReplayFast.packedGroup 6 0x40a612683b6952740a413e9047153a521c31e949b2472534c2f885991526564414884ed2065564684384b120fd521e13e85f3290d2a7654e8a99106629ea823c27d0172411ca43c63d2473521ca6188a6a08f17c42fa85f315f601dc653502985f6526c7b5c27d1ed6488c34b824d15813dae148903d206e09343e2902c9583422c56090868f1313a454542fb84fa563c0548ccb0d2e1e24911803100a2012417d82831ed240cc6fa81011d4e40f42c7949b14fd3a9e34b87070e121ce433894b90f3a1ef42c69239206d0bee0548ccb0f12012402880312b1e1a5c13e8e9f1b9a0bec75487070e121ce433894b90f3a1ef42c692391d450bee0548ccb0f1201246e680511d3e09f4ac78697244639cc2c78f6b14fe0bdc17d81071d4232143af8ea71d461a843e093ac9ed71e1434b92232935332e6658e9304fe3a3a665c2950506401a3c4c27d293e563a054d58f04fa40a474a8289201202a43c48051293d1e2613e828920121a5c9118f6b00761c1c384959120a219c4823858f0c7a29fc05c8ccd11ee2f6400b835306be1e2481f904119960eec19d55918ce21ce498594b90f3a014402487bd0b1a411c6fb904b24731a0c258847b124b389435e4597a446165a054ce950512402413e86972446073438387090ce21b2482780a90b2f4c2c3ce8cdd0b2e4db2054ce950512402413e949f20a23a54144900904fa1a5c911949b0e723dac00980510092411c2c78a7f0172519c3468f3b11e202a4492850d2472412aac7d04d2b1556363c0833ca09b413414e82912051413681c82832099562e74a8ea5050a3a4aac4cb5b1285308621481a918412ef630588029217242c4428bbc92ef17dc4bb55878bee56063d883bb0fa955ce47f81ccaa6354c4592556981b21772aa0c49509a65502ab3cbf510362fca5e8c81910662f42ab2c62f0c662fb2aadcbf1105a2fca5fec83317f9552e5f9953b905a2f22a9ac83917f554c648981811cb54cbe3d68b7289f34cbc27c55278f5a111a982c29d1ca1119e3c9879511210f6623383d9113d042e03b897908ca042a610c3af183304fc9824c0b98163082369c6d309c1302e6058833183149d62fb9274aa3f1dec315408b8362022ca3755178bee1332a89c63f1655543e31f952d0a11253e341894e883f142c957927d0cae107aa7cc1f924bd4ef611693bd0d6d4d16324863f2689537622780ef1026189431485310bb207daa47c549257920d6ab4882b106a325aa3ec8ab1405236e94c86cf11b609ea5a3c425259d1e1e5a3878696ab162419e44a9835a12a20f7c15f03dd28be519882d145d2d26227926e963b2d1c58e47878f0e2c7a5a3cb4916aa1e345a34b498f121e2c5a454679d2a03d46fb4b198c72523a3c3c78716314bb632592eca8bb11cc63140a9815206b40785401a802402284ac2912129502e3309530a80340a41448e94a7cb51f464d8c870f1a2f32031c4bf00c6129267cc68f2a3d2fde105820d05dd2fa65f48d0f17ee1e3467c52a38e4a26ca8ffc1350bda4a8a49bc7c723fd0ef61de893729b942e61b190b8a7870d346b45195a32a0d1c1ae90baa32b43141a89194a3ff1f0c8ff468b88e61a2a32fc0470cbd4eb601a86810962163c23d8aa59c4a1aea0c3c197030e177253fcaa514fd2a9e1898233251655cc12e45b5910a2224490890f0b6a146a0b3c1670cf52a965538833154949ee16882e90edd060e224927a8253060c0948150a58b0e8c41f92c4a7331be433d44f18bce125429e84f10c9d41ae4b2893c88ab1fa4211423da0d6115411e905ea71f1d3409846878d0e107a86cc7ad1021205eab28c8d1926205c6484d65869e0d4c80e4d639aca358c2ee482390662e7240ec82321b2467c41a881d19254e2e37e8504a6f351249b3c9ef145220b451252fba7ca086a97ccc5f0a8231e2970c0f91d29426e84d938f054a0a3c75650c38072430c03d52dd8d0a086a968c62903ed14be227873501de14ba951c3a925f525e62f6897896b315bc1918b5908fe0e540a4950f29094a563188551258506d60da81eea52307ec92f527b82d603bc939c1ad03ed25d64ba8b24a39f04fc4ba8496a39b0e141e351a78936132a688c5f70afd208e4118d11104a20ec6854d119a06209c688519fa4e6436641088371072341a411c823191d430ea0082009fcb1a0c258807f275a11e27efc4fb05793f4e3be833883c306a40ad843303c106c60fe81b09f0f015c01980f500f53d3e341926b08f223cc44d4c8b820237f263ecc8b18f916ee29292a2896f16cc2dd84b68daf1b5c13d4d699ad2430c8d38355233d35a66b490db068647326b4c3410692433a2eac1990342052c2e785d502c253e26b3cd671ad218aa72fc64d035a4b42676c3af263d33ae2fd87d099bb1e74a1387969963028c05f4cafa71632bc73a80431d7132be01d803f1f1932667c38353219d07ce0d681f29917322c64c8293052a3c5a64ccc8b1de20a7c9cc4c8b85420a8c14b8ee698fb31f46458eaf054a4e62645c29b2b0131f685a8ebf0532436263bd01d1ece163c8094c67858613d221ec43d078103b60118021003e004c07693530aed0eae1d58ada98af1e941c14c49861e50543b44c378ef653443ce4c0d8b0a16243ce494b8aae252a4c0c7b9102516f62ec81ee83bf1ca49ea41dd83be07742dd85bd0c12) (ReplayFast.packedGroup 6 0xe4747826b84d60a441278dcc84d70a441428e9481530bec14882851d2a02a435382fb0522216c2cc80a90d4e1a8480282cf203502a617d8291050a3a5441e82fb0522216c2cc80a9107a3cdc1669004815309ac34482fb0522166493e8a4512922534479885908f2138c0548e9104823a3a054c2fb050a166480490210152091407993eb1bed2916344874d0d71216e1208e9084d71a2444d826b114520f634782fb05220a142cc8dcd1d2a093c747468f8d4e12c401c86891e9e49ac37293be85f70bec8168599200e1b6c126958e85f720f481986890b32401c36d868f05f6093c120903d206e37d43e28aa51d2512460218490907b1664803879184fa1dd2347c6db2b1d1a36353805b2781166614582a31d250bee13e930d261600c4028804905f641343c88241049a166481c8f7b20fe564484394b7204a081405284690d4e016403e88530a1620f49eb812706e24ac482d459985223da48199037205a407c2588aed02ea016447d885b00f90bee739958b1d4a3a7c6e68241049a1a247518e911d3212c4353805902ea01f442a885b04d723cc49384790dca1ae209bc6a72779003e17d800f0d1a16641448df504a61a342cc828904fa04dc151903904d640f481687c30d1d09ae6af8d6104d51a3600782fb0d1a093c3c8ce07052237d2346c00f05f609f434b824f244609346f38dfb293e0144700868d1c120d7c3c8468d84fa1a34ac98afa8f2337ec70287c71bce38241db858f29362faa2ccc00f05f604dc6f99007202e09f414890190b322bfc80a4789a99e49c40e646dd809649b22ccc27d052240646ae8d5b04a640343e38599153a13a480986950e121b7455b8aab10662a1236ec011076d1666148901904fa35746ad80b904d60edc6388cd910663342135c69300221c2202acca918b620cc65140118ce21a4c211879d0c7a06cc964400f85f609f40388011026e003c14882892032405c3838765202a040c2598055201a09ac80984c90f1109ae14490170522406413e87070ec2406c35087391aba356c34a87090ce21b2c2cc826b12921e4480e86dd251d1e4634087c10d6909ae144827d05224064383876120360294135459d8bae1f32135c79108461b1c1e1826a8b331a5438493030b3a070496440558966040c38387391aba356c01987c70d7a25244a688f310b201ec03f8f8700aa01640ba8f37200a3d9c1058599202611ac34a804f26061c24095859d2591166601984e9129d003e008813700660bec13e9007054640e42cc8f69001e40f481b83670f824b7444b89270e0e1ce43b286bd096640d2007cf691abe358434987070e121ce43b087650ce21b2c81b903b206a1a1435084b30d72252444792dd06b60d3c816902b251e0f7c00745998022401c151903900e20bec13e8599064e40cc3838765206e132481a84b109d2040c5454599a07a004480390370f821664816868f876e0d7453580b917bd166617d8011200e0a8c81c903d206e1f04522868f159a40cc34a8599009e12342538a93128e2524285888f19f20d44815812d17b250641e0824706e2407c35393d697b31f343d887ab06752b36522903d08e250f45664a458022401c81e868f04fa0bec1519039006629149819033159a1ef481b84b115262524479894f09d240d457fc7650e0d2b3681b801105f6401c34780330f8212c45498949111e23cc67c894f08f61e3405c8ab695271aec3538247203d291681e82fb0022401c1519039205a0d7467c8895112e21644939037148a129c2588489206529169288f870d4e3ce4166901e826f04dc803829f205d04de1468289201d004609b80111526254c17d827d148a2b3412683b715f71a5c3848af78ce21e72566c2910f7a254c019807120fe0934a5b90872b22090434190250d4e0164560c6bb266601f2522c27d148904de549895305f609f409b8a45a61a488c33e86971ed504de09b902d1526254c81980110f7a00cc03882fb04fa3da40cc8175148a3a9c566903c948b254c81990390d1209045524137849a0bea008c27d05f62a4c560801112a640cc81b869700e2488c126868d1ed20664816903d0b1e05d43e28afe802309f417d8ac10d2e2a4c4a980712b2a0044840907d244609347ba819920c605d43e281368d1b1a5c823401184fa0bec5608a9329a609f44a9807100223df41268f6f0f863de425887070eca13247bb84e9194d04de57d80b9148900460198011049a41a40ba9089048212c4813805900fa214c039c50b24d5004623480a5040a00cc038858f14fe02e434688fb049a066457b8073002204dc5ec4acd8b1e29fc05c8af695830bec5498acd211619f434e8f6b049a2b027b5c0331ed609045528291210e41fcac890250d4e016435d8949129a23cc42c8479017201ea552d039206e40cc80f8aed09621a9c5524ac180e20664560508b84fa01c4911824d11ee06640288ac195820a447b4903d206e40b40ba87c506be2b4a560c1991582422ca5b907f1ef6163c57f4acd80e209f498692412616093402881992b2e2b3414894b720ce3dec82d834515a52b36038819920723da48169033205605d4276834515992a4ea438a92ab2f565c14890370f8e40b2acbd0870f8e419aacac69b04fa411aac9c69b04fa17cc47b863d26d9521e13e930d0c7a072c0e69239836609a2823d4b90e11)))) (q (q (ReplayFast.packedGroup 6 0x19cc33b86790cda199c4c68a03135602044f789e50c62279c50489e30a7a042c4ca864313fe1f7c44c89a303524b0c49692770c1a2404386842521b1226650487ad1152226404089cd078600b433b833f13fe27944f389ef13c614f4339866713e61c042ba86e1236e0c7c4df4a09810219cc33b86790cda199c5044a1b88d611bc31f94389413329c48149eb81024fea485c1fb01be497a455c92d0a311ea603a9433213507666b481d9217246520eccd6906b246520b1c1c1257d042e0b1810b0102279c4f7898d03b2268c45589fe83b327bc2a2846b0352056c21981db126627aa0b1c10b0bf602041e189e70b0e11b4014802313de26344e6816325da5094610947d27e6268c07887e11a8616b40ec89e48b5b18c426985450c8606a4064890b0f5216b4490410b8102042c4f349d386b6414a085c9ff0ce619dc33c866d0cce042c4f289aba8425532481d42113e522ae0af881928f9042e26989ef0a6e11ac33986770cf219b4333893313d62064a10947d13e6057ca1889a313c618e42c184730bc6499c481891309de1fcc2c840818102042c4cc8b85195228b2085ca09106626ac5bb8833085206a4413810b1436076c0a9815b115638c44e94a1b88d624cc50d4b77906602044ce4a09906602041c0899d02be22aa1c0c833104e28f2040c381104e20cc51e8381106619dc33c86670ce619b404094210f5a22645194381945219dc33c86670ce619b404094211442206c9128a2c8217279c29e853325d62822040c3811066269c1c088311066279c51080810a664bac50285410a6a263ca208a0a81030e04418883313ce288466c8a2d113e2224435888710f622140d487df02e200a4011808114165104078898f03fe03240858f3f0ada2812040c7ad0c96190c2698081143217cca778b76870326ac44f9277125a06a421486730cee19e43368667284205c44f38029004628a451985eb0a32283ca2080f1132203241c045198a6e14621c0ca2901e615143d4838103fe283c504856d1e7d33664138ca9903628a2085c1550192042a653c57325d528561dd8313250928461dd896e93cf279c50a8a1098cf06cc2284a159066285262dcfd1286e0d141a790ce98431ec4326816b28e52eb633b86790cce19cc336942096a7188430d85dc956b2ad45a980c919d12eae7598ed505163c2a5d4cba912a2342a5d4d3d3193e20ac6494ba78ba617340e381bf25911f0e5d387c10f86459486582951e112e9e5d38ba90f8e433c14a8f0c975343b414a8f28974f463c3e3916a974b1beca4844918d0212c42484ba38d36213a589c2ab07ba51d248fc15925ad05f62f1817d164923f607b8dcc8a2b3b94759827f1da912d624a847309a612d470c85148b7f190c24a858308e6247c2df88fd121e2c4a5d0c6fd0ed92e7e9d38fdc97370c743b8441d80ee10725ccc1fb28852e5e227932c971f17cc4c34b79a6fe415a5b3c15f29f12c4e25a8b0f80e25502562c78f100525be0b587b112dd10761d7841c95870ebc09f8bdc927f17b449f4aa5a6da4c2a280c021004e03c45fb406d80da319a1c0c0c90a0219741c047e38f5e1eac411407580ea1f8a52fc5db245e0274193924c90471dc4943876e888f231c91a43b9a73e4af203acb97173218bc56183b900ea208c55287ad0f9e2e3c5b3844714be1a4449692770e4e2c3c91f8ac516f2227c44c8b1296cf0ee41db44478f0a2b0c5cc807510462a9458884250f5a0ee49dc8ac5088e2e6c5bc44478f0a1eb42238b130ff62d9a5cdc3c300ea2d9ca418423075e1fec82f81fb16252e665618b9b07722e645d487ad16c12e665cb883900e92e5e5618ba0929f00e44a74b77804600b40b794728d631e3409f8497074a1ac25bac7ad0f9d2db63ce8b618be61f5257fc56f0a0d2b0e56183b915fe2c3e3d693b895872db4561882300e92b0e5b08ac3161d2d86393844f21b22bfa561cac315ff2bfc03a4ac383ae4b3456183b90f5a1f5403a85df0be62d845ba8b0f18422e625b8c05f02dd25d60238150883b04fc4ba417d883a05f25b7c1a924792b362f28c2093730c7c4dc43b987722b345cf8ba1105a01d2566c3b9159a2db64198074877301d41dc882390462e8441d8ba6904720c441143b98fc60ee4588c72721b11f8e3f1807495ff20cc4168b9e954b2e8441c8ba88fc75024419881b17451a1e09f95308a3318c432743b98a320efc1dc80750d0e20c440d882d174a2eac5b78b65259a113c5bb870b16211a1e5d48b6716e220dc4108ba7175a4b342278b7912d62c4a28cc3a1154a0eec03a8aff158a50245b8815916ce01d4212844f088a1eb45898b790e22520c0d4831f110a221c44492c511a6232c48783d1079a48d41be87d90fc616e43d3953310161a1c5d3870d0e6a1d7428c8b9695ff20c4419881b16c22e8c5b68b9d089e4b34587870b16e92bee253848925592a965528acd975201d441c8ba0954b01d41e0881b105a112c5d54a9d80ae12c403d93330d791ad61ea83388b331a0c256874508f2389435a42fb8d921d840d340a98b320bec14880a91d1d2a4eab18bc894d71a9c02d93bc815302a417d82910f223a7a522c6b900e6251a054c0a905f60a44751485b8bea229a054c59905f60a440548e8e84d72f2440d8bf4815302a4258826b05f520f61b8833a81530bec14885990152) (q (ReplayFast.packedGroup 6 0x13ec24445118b12161435c86b7026212c43de8d9f25b636521cec06104fa0e7490e448b8b0a162c1e2c18f12e901861e287850b9a170403087cd077b0ef464e4453896233a2030c62100c21734405843785a620321e2cd9f194a366c03a82a31a5901866c48075052a34b2022c0451b1201846c8829304220cae15c80748493046c6af404580c236440228d830596364c22986230c420fe42e782cd03ee351c2e5861f059e14c46ce85cd28e20924195880116690cae30184371abe14440648d9702362a22124cc2b164e145c064831514e5086e6c98453074217342e78d8d07320f141b98bfe8187015c07d807a80c3086c0228d8304160e8410885870b0a162c2e685c11bea3534020832b1a3601841248d891b324b7444a88630916367c3e987c517d6163c6ca804b1a5a00bc14a80a116ca030c15d84e32a91122e1248d89042232946cd8297194a105615d807484930cac68d80450492360a195cdf51a9a086c1d085cf0b8201c40ba819f0656367c1d085cd0b8236643e987c515a50cae696821b194a366c2e08df50742173c038819f1a9a05d410882a300ea0aec18c8ad10e9a366210dc35506b637dc6c840458742089c195804506aa0d0c32c8bdd1b220f546c64045873a0cac02282d1043621a41ba8d8d065616241b8858b067e0f546c883c311261fdc20a404584360cac43483751b1a16241b8858b067e0f546c883c311261fdc02284159b12117c1498414808b086c2458d95008a351c97d8d9d05a60caa434c21b111a142c195822b04521aa402d8d9d05d2351a2b4c0470b0e16142c58611137605440c5808929b1122e44b8927112a2164431832b04221614696803d1be615a46c8829f10d2346c02c8de700f6129c24584e3018921a66cc86a710d2365c43f84a7271121fe30f85850c2221fa434c5850982122c27d82bf00e915a644a88591a5a37cc44b89270b0a2df44348d1b098215a46cc8b8709f61a9c6cf938f1b3521a619580591bce21a46fbcd4d1beb070c6af4de781ea379a6f9c32b0096013c68d8d4d00b205d44348ca91bcf04046a382d11b112df66968d9716fa012c0278d1b1a9a0164081886896fb365c44b89270c3e16143088d990d4e4e24253887f96fa122a10dc39d04350cae195839d8d0a3662195c32b1136223c2e683a10b9e089c1ce86590437086c01e8d2c865717341d085cf044e0e7432c8d9306ee0cac43f888d1bce4b1c6cc4de780024b746cc4659868655dc6c6432b9b260ddc1158d9306ee19646f38d8d065600241144de78b9a0e842e78227073a55da6e6c5c1295121a601b835b02ea500c10d40d1914221a40684d6985023c5a6b0c27d050a488c73c4d5d9aba3584768828f1dcd35861528291223535767789123051a45d26add52b285e0a0c89b4d43aa56459a65fccbf052a0a7414190a4997f32d475f827f1dbd32d614282971d5932963498c0c9753062c954481f8aae156c65248158b0a52621dec7bd17520ef440f881486b30d641ea8900936f178c4db4c9d877a32d464e4815902a324265ad557191d328e65f883319692c6631f8b7c904320842a9854f151d2086545855b194520262eb88090a510ef65d488271042206c684437f8a9a2c621acc3bd06b20dfc7c4835d1fd507660ec91951ad131c66388c6d105631ca0ecd3c303b10d661de837f06aa0d647ca43ed87da4e5228ac5151a8642ac14190989a870a5414491189997332ca004d0b87760ce267cccf9231a1d348c84cf98e7a1d0c8c5447b896211ea4b3c7e912cd33a601c8f4e99b300e47f24ca980664f9a5acc2952769135606484d49437286c5ac4bdd8b162f725aec2ad16b92c4e5b58b128d6b0e1435a416d889605b21fac2af07e9329e05894fa837b18ec0de4c99a85a0202302c5730c09316e0fe950c83470e940d1460d8c861832610c1fb02412f762e7946482f318d40bc4b778bd62f7257bc43127e12a8612b819504b128e6330866b0f5e2db211fc23f073928de63e82c0945f3e841448e7a85830b0403a4a2582ea01f250ec63f0c7a1a7a504c297053a3a3a501d153217a0a5477b49f78c764b524f5d0cd053a3aca4f3c6cf066527963318af693c73e0c73a8f93053a01d24f0c5371541277684184ed20f5275e73f8e8d068e39f24e9c34f13a52736155930c93571cd4a6e4899889e1cd407784f88103226404087bd26cd226604087bd289102064d5808113b627345168445135602044ed8899139a4cbc51649cd935627bc4d58ca8939308cc1dd825c9157179c72d8181115526ae4d58898821324e44368108937f17dc26549ab935602044eb883313c126b631d9426935712741c0c38113fe20645014899944a02044ee89f7135628e496688989357209c4fb499f8c5207424c6c5f126d522665178831106e28da12ac5712715020604088990102095441c936692df04441774899a892289212ac9ef01025122085c44d04aa05ac96840818102042c44c898d133e27fc319899513ce1514961892d24ee25bc4e687111346489404086730cee19e43368667120525be1dd951512de054c4d181a924fd267e04089ee931b279c040810b113226349fc808113fd26364cf8a2d139228f42a283c30ce619dc31987ef258624b449792770d7e125c50e863d1cbe26b40d494b49203316c7e8834706a2326244cc9eb0102) (ReplayFast.packedGroup 6 0x135c4e8456986b642f22afc31b00e915764198b1a8a2f19fc36186b70a23501438a44cd8d362362260c8311695124623394ac871b02941c6445f8d5612921e2c5f526b90e764168c1a85730ae41c7d31500e90aae34b825884cf33f4383424982d6037c0fb42478b162d52117c5fb1bb50876157807483170ab403a41578e821b0c27686ec80fb0aac03a40618d8e099c3a386a1115a238c38a40458c42536a01ac2b700e900260048d6d00fa094402280091ada01f40c58d9f1b32363c3e280351b1217042e687d31a5a055c6ca861f0c221a5c6cd8509053a13b41108b94808b00246b6804500fa062c6cf8d991b1e1f142e085cd0fa634b40ab8d950092187c30888f7056e09146cd850900c213b46c6834717bd062e2c485850b9a170434d82510faa1e6a0abc585001235b44b4807d0982254c022861f0c22141c15b877480fb011401a8d89001235b430f85890b0a184468d807d1b1e062c0b88d9902ae0adc6968d9b02021d4410e8d9512a625a428383bf0ada15bc97b8ab114d229fc3c58d9e843b13b466c421b91f62194062418b801235b40228d1b006a36246cc8d2d0202055c13e82b71b3619fc3a8818b1b2a12c457684ed11f2255c4a686510d71062e0048d6d0c3e16142c5861112a625a4028850702a215b42b78d4d148629a409f8a7e82af36640048d6d1a36172c2e087751b2a132c258818b194a534c6cf81571a99062e6ca8d2d006a362430f86111b36142414e8b8c82af346c0048d6d00fa363c3ba8d95092223c4121850b0abd02fe71286b880fb34b46cc8d1b001235b402283a100fa35340ba85c10b9e067c01a8d890b0a172c08080bf12a625a43ba84cd056e15b42b78d9b0ea2290a05fc0351b12346c0808d99001235b402283a100fa35340ba85c10b9e067c2e58d950996336425884ed1596366c1af8ca51b3d01f62c2858b0b9e1704026815103860682030c5890b1617342e7833d2af60cea022c035001235b431186210b12162c02283f907f60cec1c7838502ae097431185850b161844024815103160742022c0450b12162c19e8d91001235b431185850c22055c026815103a2063410d8d8e808b16242c5833d00c20dc403e8d8f0712360c69680351b1200246b682511b32346c0808033008901f66968d8d1b2200246b685cd0b9e0e841a0839b017e091468d40619a5a16242c5833d1b1a36440048d6d00c2346c12282511b06363c1ba83410c4618442b481d280c316242c5833d1b1a36440048d6d00c2360c03e8243017d055e311861103a502fe01a8d89020201c46c880091ada188c3088d8f08be074c2c2858b0b9e17040268151034207f4532407d801235b41a082431b1d018601980351b12040401a8071001235b42c285cb0b8201844a989690eea3f7c26640619b321a9c02c8d95096201ec429850b0459011602c80091ada161496388a110b201ec25384b112d2365201ac0091ada16242c580451a3600d41588d2d1b22090412683171b06363c030833d17ba363410d834106ea379c5304061808a346c0048d6d0482360c02c8d99006a34b401982b31b360ac431186210b1216142c583f907f6379c19d8371258e226c45088f310b22bb403d8d95094e25a201ac0451a3600246b68061261a353401a8241049a360c6c78d9900b21a9c03e8d9509622894429850b045e0dc41ba92b11b1901f600487751ad9018602280091ada17342e08d9f00c209041268d831b1e36643e986810f8a530c6cc86a71a3601642e585c11b2a132c01c84b10d76251c4a6850b10b208bc03e83a517a901860048d6d00c209346c74061808a346c6a68035001235b42c281750482360c6cc80590d4e1a043e293ad1b2a25a42538ac0808b00241278d6c801316142c580451b1e02fc00483c51a9900260048d9f00c208442c38ca50575010602595488013018413e80411b321a141b3821d017e01146c780091b2a055c6c182531b3202fc0258897124e018410885851b12091c24784a7098205143ad8d96848f1a5415d4157817e01141258d8e828b1a1408bc6a70d710026030827d008236643428367043a224c43a888d0a1602fc0228d8f0b12162c2c7824b1b0605140048127258e20f46c640bf82ae362468d8037008a363c6cc8685073a225444b8859124e02fc0798117094e12cc03b8d971a5a32a428b8d471b36091c28886a70ab9091e39c873b0afa148c6ce411782ae36246cc8d1b006e0e7444b8927112a2164446850b0d0a01146c782471b06016435392c700fa1aec1b881710f7a0f0205fcd1b006e0e7444a885910c6055c6c4806104fa01146c785ef1b2e19646ce85810ec6129c696824909c602fc0518d47022e4b8a124c4a7049215fa32cc0451b1e346c01b81571b121a141ce889510b2225c49385ef1b2e1a8432c85171b361cec28846598d421d0c35c45ef8966160603d80590abb091c6c141579a3615746cb8107006e0e7444788b1112e249c44a891110b2018413e8d170b0236643ad84b302ae1af441c83088abb346c17a85ef0aba36622f7cd1b1b3200dc1ce889510b2030c6a38897124e2234285868527a23674173855fa4d6360a2aec0610422145c15d4157820e00dc342875b0966030c35c86bd0aba01ec03f855f0d421a9435185ef09a6055c440890d0a35161e18580608a2f161425384b11b2a))) (q (ReplayFast.packedGroup 6 0x89c1309552a03f0c5c08e501d885a4b1280dd03f20a20d448044907920e13ba80bc3af17652ae641988271571404e78f8aaea00f02042b58cbea00b15c4a844fdf8be61f322d3c5350b4d360e2f9958096af360c4138b569b07360c5a74fd19fbe3f427f5c83314ed124e41984929fcb233c44841678b0a06f431d925902cd3f7e40d8b2119e93f562c2953725953f465908cf69f6b281c4558a1299af3ed441d883319ad3ed6667883119a53ece5c58cf1106233d27d7c52b010116a63ba85a89f2b20c45f94f7b888e312a661c56f19853de696487029eeb1bf403a44b58bc614d425a4f6b81024d4a72ec6431cb917e62fc94fe9ed32e946244f4f8f5e1eac5d24f398f0a4a225abc83316ad3816a5e87d488b7116c7024d8390362d3252fc5d71b06297a79bcc9d08de4b940404f2985463a6a18cc31900e93c7e40d8aac9def20cc55c4ed19da2206c4138cd29da333544198cda80ff1af4999807e84ab095403a4ea78b92176c3e649718bee25c2751c3bb076d3a7e40d8e9e9d333a6440d882718393a7e4138b029d3330944198c1e9d272c244198b04885f10bc6094973889205ac0f844819c4a1414283848112e53a4607793a89d1b06e422192f29ce74f649ff88331036341a72fc83317f539263c68d089c4b1bfc9e44aab90662aaa70cc92f0a31382634a84c888b7119422d90449c0b410422e90609357025412c433ba46e0cea0fac44f03ea4ce40408b8c83eb113c4d580ef0bb607d26cfc5c70b92367a701c8311a1137ee22782f29bef204440785db25a137d622782f089eb1a0c535415d803e057427a4de79bce417a6f9c8fb0829379e2329042933320cc4cc45998d4216626edcacf07462b626cfc80d0c5207c26cec833157d0ad615a807491231cd40408890928323644d945b3861601d22d8c8311559111e4188c4e86db0c7c4a0836d117e16cc2d884469b2f44343a6910e8983365c2604d9b907620cc5834d9990622c0a6cbc83b16a320cc5a844c189822d32629c83b1066314a0d0cc0b107620c460e416182c206826cac6e500e9364e3d68d91a74650724bbc95312ed126624c857a87ef189431383f69b1f0edc3d5879c8c47188ca27409981324d2a6c6c5710dfa1dc26c4c6f32731360e2b6809d2a2d1f4e34d87d29adb14c40404ccd84ca2072664c6fd0ed131ae07782f097172e2c419882f19090e4e6358cc9106633321c8c391072601b26b4d0ef24020d248df4d5f87ca0f8c653862a81c307ec0704d5d960a206c58140e18e5203825fec2911c912eae4138bfc95e32bc4aaf8ae894572c8464148ef9faa431c1a7919691c73ecc8b58353229d16f6471913717560a24866452d944e28ac40d89ec81c303842b5852d11de189c2de46178c2e0fea6adcd5b1aba0a4c14a8f1a9abb4e4c8bc4d5ba1b642dc14c8ec09a9b09fc8a24d4786ce457a534ce7514d23e0a6a1ceb121520a748604d2da6fa4dea68dcf2b06a63bfa68bc4b11a2d2d565768b5490e321c49e34d1780b21a9c99a4cfd8d021f045354a9d80722a725cfc46f173d33a6309861701650c86190830699b332741764cbf88da11bc294808097ab2f5403a429b997e3364772829b1e153366152829922cd32fe8b08f03053a47222cec5c50b3905f609f817c99531da416d8256936f18d44db4b9f88da2e7c0404c9d8e520204a0a4beb8c8653a25efd30f17be3c6c141914497bf0a641408ee097bb2f7c5ee8fb297bf531c5eecbdd06ae0d148a84bdd9f6a0d047d84bd59aba2f545ee82831ad12f765ea914105323b7a5eac29b053a0a1476b4b9f8ad614aa5cac049293d2e365ad9254815302a481c4a09971a282480c82951d492e3680495451d2923ee65f88fa970f012498583b696fb0a0c7d88fc1068e3eca5bdc29d222d2dae5b58fa522720d4c8934b6b96d63ebc1a2912e96d70d7c1a38fa296cb0d1c59a4b559f5a3e8414e8e78966b4494770829d22992c9e1428f2a95db2bb414182911f792bb673d82851d152b4e9118665299d29865308b6b11ed2b466ad8d42914f2a9445348fb91f62b44151909495a33abc1458ed095973b0414190a6958352c45cf4a8995122b047d9834f229d2b061ad83431f612a2685593ab1f0526ee4dd8ee893d727ac8554a6985063e02530c6630cca4a7c13d4a438352489c3884569948615a47e34a4386860d147c54a2588e6152442249dd86720f1c338802504f5274617a810701f639c24ddcf1f052e3ada136c26d00e925d680a906506864162488c63b0be6229a486c1ad2501042608492bc91f732fc85a912305123bc247cd00520220dec80548e397560a441519098915b070c58545bb8b9a16ea44bc52503ed224e449889722be0d0c85b489786ba0d1c85448959dc60d1c7794893a2d642ac1a8914e911b17dcab7487f8efa1ad243ec16b08922dea43ac5cd249e2452434c73b27dd11e6344803f08f121568248e0302023a82429c855108e02f241ec289051a35d2400c7d507790bfe01982fe8fef30343e647c580ea1e6e0548ea520720a2480c47638be6177239bc9dd1d411a9604093490e6d0ade34b82b724451a8e3f287e711224d5232cce550fe63942328c20b041a0bb2311c7e50fce21f49aa44d789ae273a308c70b181517be3708c8c8b9f0c7c60445878be6161a2e5c82f185d161e3ca87cc8b03) (q (ReplayFast.packedGroup 6 0x1a34811492981b207da434d3ed150d219628b800a90bf2aac83d4849873e1ed464e4107820e393c07f8de287e3423c7a190d719fa436a19fc3f10f020cfa28bc7270779002e3b4800b0a2e1da4005917722ea1cf406247f39c5a49ac87d4517a2ea45dc39e88170ffe1ef48b986a10a2d1c5e4f9829b946620cc51041b1896245ba0abc85f2585031684486c31a0620cc68740c19da224a2005c00b146e1da40ab829a8007030400180c482af18fc1048157036250ec54d881713661894284869d048626cc3d6850d0c4a1f342848aff11bd01a6055806581e201940344301990a2bac64b9327179506c60ab83bf102e18fc90a820913661894314850928861a7481081fe82af416c104937902ae0c040d8871686030af431f830104421a7428483c1199a4a62180c81d26f208249b983c1089620720abc20902ae094403a822106020af214dc00b146e1da4271829b076e1a6c845429ba0b64224232829b238e472c8e488690cfe1a844aa82250d6e1b0e41c902e8b1f08dc46c415795620bdc844400b946e055c00544ad82b626e20abc76904a2416c40b8157211242942328cd72762511a0abc9b30f5a1f940ab4051806601ea005ca37001601443b482bd1536082440b84ad0f5a11d42fb80810f9a1a6c19391a7128112b61048817136643643d6862505ba047c39685750a62171424f87cd0d3625020abc7d5076e17ccac1405180161da482d8a370412420c3f9864b094e4de40ab869d12a601442c2808b0be212b41e094ad29d60e2ca8288d8895b422423290a51bce0a6c7228f03022a12b47aa4157a0b61da400587f3211211949bc908301e628dc0ab82430d8608842c746c38412143436191a711b253aa3f9d05b0ed228dc95d800b01e64224232815726f2420c83e86c384121b0c02683c101161c5e0fe879917d241d2361c1cb243e07f4a7583c08a1b17142e3821b8d664a4a005c21b00161da4286465988a20bca286c5f71536205c35787ad064e1f32005c21b0ed228dc0058769057a143482d8817152215e616b90d884371da482d8a37043615e4110869d0b1f1a6c03a898d17d23c6a2bcc2bd146e082482d876906032074558937901f60b74351421b8ed228dc005850d25760c02005d2bb151a15e48fb91ed1e2647e400584b104350c063b4905b0602090c3618ab086030af412e905f05b203ea09ec94518bd04e6419882719b5028e515892915e21c5ca1f813d027219642c78f1123e23d7c14e87f300ae028c43989fd13f20c020abcf03053639148e591c9288e470c01980c50d1221944248156925331cc63a881918d91c5e7f48e8109da3f8a138c27100e91b0e5ea8dd71ca2394c84d8e4d1c2a1b0c34487171252055a54dc817243e26ca548d2bb0afe42ac54d8a911552152478991f909da47b2855cbd51bae0414005505f95362a0c232944697ab040478c8f1720be3b2207dc0fb1bae03dc6f142bd857a2f52852d08908ca335c78191c909d6471210dc1010435426e9828dd681f703ec0808e6ea13303bc0ff4f1b9e360a749015095835e0542845c81716db0edc4d987ad0fca2db2844c8351919019603280f0a107467ca064ab195662aa44158ab0a10317143e6507f88a20bb283ec44b29592ade0f581fe95572aac55b883915592aae4168aaaa0f72a1c542882b15011966726943d1caa19642c78c88a0d34f3c91d82009adb11b46b640c38962030a083c10701f63d82831c20d24b21b5a82fc6c312b9416e3a987492401414e5c993c6a0a31a6c64e48538066028c4298f86a02f0b943524037806e4f8420c41458d0a1a9c0a289471292142c447822d00024872061c0390d06030c99993d095172a2c40fc551103d27864f08a9a92bb4f2c4ae8716895b00cc6ed94f3018511e605180f90959086e01f829d09da086c23c40d181464f1c02d80d095172a2c2a79458895b12b4274868325412a2e54d85551515382670487009bb7028c9f443a99bb60ea480b504d8bca2b0a823c1fd012e0efc4918b808b7f178c2df5041889e1c9c6fb503fa74a32ac2a58cc4a07b152c54c4d958e1632422e7c5cf185d364609f85e525f92e763d68d111b211b863708d051b2a334a2f7c5ef18d92e463a886e38cfe04da370c6e3173a1b845c84f298cca4ae2552d0731e52403a371c6e30dd2333a42dd5371ef11eee2fa8775154a216a11fc7bb047d3afe75f83511dfd0f162fa83c51175322e6458e9aa0773c0c8b082952189225e3268896a07320b4a6683bca06f0ef468292cd189d33261108074861f0c3c66450359c5a03d47a646c78d8e1c5602c86a9045a257438a503389da41b2817c8371e6f20b46824b1d846e336238bc6a90e2d1e1e3c38b1c90d319fc4344cb5853a32d223dc68308f5205e73988169bbf0b7498e49e788da3cda486c1fb1219106601b841888f313b423c424988920922157c2af13cd2d663428b588e331c7c38c8725010219ea05ac033016926e621989b895f7138c57d4c198bca30622cbc69b0b2d1a36342868c8f0f1ef43c348fd9bbe519c07d88fc878b1df41e2502d85863362810c44f0d453976119839e91a30ebc0bb45b7a4ee39742db86ea8b4f134c2d343d38f4a1f8446388d10f1e0e0c1e9902110053cde33386771e6d40ae227872701be37da813c31700e91cb6236846f1ad91a8e351872ca043) (ReplayFast.packedGroup 6 0x15b431f9443175237e2098c07510be1c2436086cd0d96205498c8bdf02620bdc63880b926ea323c0848c86826343ec8bb91730d52144409846d5a066002c16883bd26f21a5c104850d04ba1b5437989891016534c90f46d5a0fa01d442f800b0d2e1c2433886cb0eea488ca5c94970782202c5ef922f27ca0bdc65186d51c59417e81982eea0b704443b748098a52202424f9292a0a7317c29a8c788437262410d44e7a23645dc3638e2c85a30ae4188831309ce0b4481a883da1b220a2273c30b00ea0c4c0059033107a40d432583750f5a185431286290d963de413393a30b8a17dc273402b803200ac0a85051a1021aca41ec009107a34e281ac313102d40ce1898828a05f18540e84de38d260eda6cbc1d3035a07fa691c7ff102d3336540882f150d2a6e6459042946342b4716916f0daa430a4f8ce2d1e9a45848b791730f8e2a7236ad16f096245ca083c1070daa38b2081c1031bc503ee07d8ccc92c73c54737938709e91f4e3e98e0c8dab1b548b849598bb64ee2492c4b1124a253a3e9c2011c99040e0818f1301ea3d82081c10301fa39ba34ec05f12c5141e8a8837b22d9014602c805089cf14c42be44378be617dc4b4439b8c2a25621bac7ad086e26ca0d5c61503550b4e51889f0818b204440b400b8016031481982d3018a40bc00584e7049a365c81a83b7102e1eb43ea85c90be62e8c1cd850506ea46943a691a28a0b06846218c0889cf0afc169902f00160b14164883485a740bc41440c5818a40bc0058829102e1eb4169824d062e0edc3ea930d0be617dc0e58969023614142738cd685a7141c062902f1052205c3d687170412002c16986a3101a1a7434d86150c4a14243e68cd71a22139a283d02f105203140058a9b102e26cc86c86150c4a18a43f281d10fa6348c08d850719ae139c95d824d16e9348e22781fe8fa71eb42fd814d031a1f4c3ce8d22818b002c15f82c9018a002c15f82c521b240bc40b40c5a05e0312819c2cf20650b2e1658828a06740cc8fd873d23f940d68e4874d238d40ce3a1874d2401380ea15879c85970b2c41ad0d9102d20a606288351052380c6474829906e20a2518ca31106220ec5134a3193da20bc4fd48218ab220824f8ca31143e20cc4f84e4f849a1332722c3b7077904f6722813c926f24dc56d44cd84121332651cca3107220b465b4de39c9e375c07c8de2a01f47f43298f629ebb3d747294fe9904e3a4a7e8c2c9057d3d1e7378f471ec61ea47a14fc59fd2408a7c4c18f27713c5e54890bb068a3e22548c34306b63f124cfca9123f113ae30a899e89cf139c8fc84eb1e2d28ae7e88a2a899b1eb44d983b708ee1acc2664fe99d361ea4807480f8d423fa23d4c6a70d0a1adc9a093b4867f1ea44078025067d40be189800a9c8b2514722881b19713fa6342934308313d7671186531bc51d8e2c287629e7b0c1c2398fd09e37126c768c49f0aed1ea696686d7101d13ae27491f0857f0afc3d444e7a9ee13ac2738f10952344f414590d490cb0b7c35140a385b62a42005c00b014621948b991750cfe1d3476847f3a2e61ef425385f70d7a1f544a3824304a2142c3f94ed18f7a0af416d82e11c293a068b8847922dd335e66b8c6e9ca3335c6378c73105e31b2725cc4b18a630c2722c945196d38565488f4c90cb028c4329175018a1d348b94ccda06a3b9a548ca6b21f51b5607e8f4c87931e4c1e4422384124142110c4c11661028e051800b199a2a4415e8a3704121eb436a849d05be1cd4398880d0d4a0884111869b0b0e09ec1db8025243e0efc0a84db7997620cc6594d0f9552124c5414a9181462a4241ac83b10692a4654880c4905320a46484ccd8146205a548c7530eb247ea051c00b10ca028c39387710ac60af416d86d5146e02042b685710c7e0b7c1708ccd0eea46a40e9930d15213336104873904fa087c1108915193a2e0466680fb10d20c0c22e88b31eba47a48299108999b094404f83b700be1e4c939848f03fe543a640ca39076d028e0058727014531d68389023275e3cf25f4cc9118122f249938c8295ff299c4198a6c946720cc52047219492291c40c8a4081470af451b88650016028c1d889b9018217dc36a820905c21c8434e8953122a1f343c98c9c8e4326e436a820905be1c8422e886901f609445c387cf04422452390d1e523d613b47874307827a11cc51540cd95fe47ba051ca372576002c4328771057a1ef439c870d0e4203cc2b5904701820b6c066825117d20b7c51980c12576082439c870d027a028c183869b116632745c98793145611cc8f78f5f278e442a051c0c1287a2f5409a80a297d3045474d903320e52f5609e8a2b2a6231e44fed411190103364dc80f30a6628dc104825d288e01c404281110232119409281cb027a28ac09a8473019a27f457fcf5f275e442a558ca8714ca29bc9938a3e946711748f48f5d23ca2a747254721946e4aec3b882bd0daa03042bb93710e4208244dc8a910d3619ec3c98ab108ca511c12880fb14652ac609e8a2b10d211cc555cf1101ee3d7a548c3b704a203ec546c86914672ae480946038c062cb2510c9150cf61f342c4951e93fb11cca9891f10dd231fa4fcc64d2ad127ce06c925e93730e045168a2910364ff24c6d3e31b6d25563c083388d1b129c12b83bf04b226ac046924b125207fc8078f3d20e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c3af86c9011a1a5c384877524460fde31f94e685671b047734137a3ce3c3c27491e4811b002c057876104b1021600580af0ebe1d843648109010a082434b81370dfa0ef40608915193a06d44a9808d0f9e0944264408d827a023479e8f5e826f002c0428b95015e002c1de808504121b243af81090d2e245464e81b514561c24271876117021dd491180fb25d221a43908aff027e3e647f38ded08a63f8a042c00b015e1d843af8109077a1ef412c87390e461aa410682df010a09f437e826f1e9e2e947a380c1036a0104046809b0d190236515813d1e7a2bec8b78f11221647bc55580d0810b02bc35482df041a1ce400587610ebe04241de87bd026e1c8c12b83bf04b21b2423786f91b1224540da84c3012202141068915036a02341599299090e0fda261c20d0f7a04dc12b83bf04b2042431f808d0c4e136c0e9868d2461023631f85030096123c261808d25822882237c00b015e1d7c1de87390d92030438486950d26258409e943d1e7a442c23791ee837306e49c846a9815e002c342c7610571194e40c89fa836b17cc3c987cc826f36146bb8db91a92016c342813682cb05940da44a7835a319a237cf5f19fa47d21f5c27f22750426236846f1f5d036e1f58e6e815f036c00580af16ba036c00580af055a04243f9801510dd02be08480db015e20f416e8109015e20f421286f301b6098441487ad136648fc3ec812b04ae392c1dd8505148637ec11040af8212036c00580af015623dc37d87f2815f002c06d87390de61b3c3b78259015e15c42b98119012203cc936865304fa129a329c0750e121aa49c840af8de6002c06d820d0d9e042439682590ede02bc37d86fd1312202c32988d8815f1b3c03a87f3015e4e444b186a98d261aa43e08d5a92c709643b787090ada0ca4550944291ef23dc9bc82dd21b123de10682dd26e51fce96694ca81f33d3407c91708de7036c0848313058a20f2283c50721f51aa69c8812b0cfa1a4c6ad86f31c2a0fc614a83f087d73b9c07f8f1283731bcc6ad4109902e002c06d8109062606e43b785710d9e0ab434b870883730c4c3b780db0016042415686970d9e1c242b184fd055a1a5c437922300260054a6583eb037203c21f5c2f307d6074a1f6cec912c63c42084c00b01b6042437e807506261dbc2b8856d0ac613dc27e8d3b0262096412b83bd077e0ca4a6583ed05e601749dd88ff037306e40e94329803a4b9a084c73900160c4c3b78259021209f419480f30ae6046408886dd094f31d487d90ad22ee3d34834916e8653002c08486fb01b609f4189825707420964038876f0a661ce4367820d077a1ef41dd83bf018226e47a786530cf6162447b81ff094e1fcc19480f71e8e02ac07782590aee018c4d585f713f10ca643483290c62404a253cec91d6a3c543548685094e29ac2bb80ef1e8d23de3de86d48fe743ec85687a922e5042618982590ede1ce400580db0d9e01d438486950d2604242b981112722356c37980c1077a04f4a1e8f3d0e2b45bc14a90d28213002c06d86cf0e121a4c34a80750626095c1d0825900e21dbc29987392722356c1de8ea316fe0304a1e8a2b0c6a0ca405c8ee71d920bdc67e8af102122fa2194c8690e423a640ac832920251bce7648cfd1cdd1b567e290708d533b2475a81451e29194e35984bf1da117fe4388e6e8a2342b43608f4d22de00f410088611961133608280f71ec10b463678708856718fc6f241319aea368c14a8d388257144435440db8262002c168869701b604ac40b825116d904ae16880db026204ac159900704a21332159c9b30c4a01241288b85099a2dd46fc8d6c82570b4406d82b30262002c177905b1372012434b820904a204ac7a787cf170237e2095c04911ed036e159813100160b4434b820901b60bbc40b87ff0f5a26cca0e86150c4a18a4365812b0ca6144438b821b128214349d0944309361f3408a88df0a0504ae00582d101b61a5c0988817136618a43d6941d05660bb4177825d077e2adca2140db856604c43b7825d077e036c86c89b30c2a18a4074c1d101d203b608a82ee81d32adc17740db82620acc12e83bf0ede0bbc17686d505660bb417789b905a204c4379821f04ba0eec3b7820901d2045406d955901be04ac0968451205e17fa074c2b305da0bbc098825d077e2adc15982ef00161bcc09882d1041226e47a7821f0dfa09741dd876f0d2e0bb438a857701da148407780e9005e04ac3598451025a496a38ac00b0de604c4168820913723d3c1598739094e1fcc74d8c8b1bfa41c417f90228de7002c1688131056609741df876f0d2e488c17782ed0dab1b5455b81ca8dab04540e546c79b2e072a360d16f09d245c2159c00b05a204c481a82b30d2e192c02289b30c2a18a47bc8765197e393a354d1770e8645ca329d0fb223645dc71691730e861b1a288c7490eb247f2098c1311051139e78c8ed70ca639ba098c7392066002c168869704120ef43ff905f0262401c3b78111022a15c427386f509d72624275880a89cf144427380750e120a0c36090f722861c5471145119e323b2476b86c71bad139e27390fa8263417c1de903300160b449bc876f02621a5c10486fd0dea262410d880b0a42236424d8576826340cc00582d1077a1ffc82f876f0a664de4063864b0e721a5c10486d500e2012402e924b0262) (ReplayFast.packedGroup 6 0x1dbc2b88573022a030495d823d020604941834103820645ba09bc085007a0b64083c243057102f633080bc81f720cc54a40af83660fe201ec03d0626021401e82cf059500f604280af046620a428b83bd01f6092c122876f26f200f4105800b05721b3c16b935509f21a4c37d86f90aee01d404e8937207503ee01e80fb10bd03e66f189150f9d036e07c90b3096204da066c13f108902be0058085041600f408380af019a1cb4125823701b61dbc1db8de3048a08d415c86cf0cf624542c4877b0f262e043e787d5027a28ac70785c3040211cc06086fd09ee13f425a4201a2de2aac54640cd848a0332057c085020e092c0058237041602bc39680db102d02be6f180ae83633cf409e4107807a041c07d81b121b22a320d8c0fb001602141058237020e1cb416b82b90d2e25040d84107840200f4005875f0e4e041c5464201807a03ec05141b1807a2a32084c9e1155102be36480ae81f306c471640bd8cd21c22057c091102d00f6188803c80af45e46a690da807b015c03a80af01f2021401e876f0ae615c412180f300164c5436780bd0d2a1c2205ec00b010a090c03a93150d9e4e4412587390402089401f87090d26356c3e081091292211c479825b077a1fcc05080bd08f638b414a8e0c817b00fc1558ca308e602f2155d45d18e1096e2bc80c1027a50f479e42259dce39bc6eb80c31e31080638a8f1080af02bc00586fb01f2021401e876f0ae615c41218b9f04160ae402b848904020ef416b862284030214005820b1e9e06d411b8ba480af0214057800b0dea1bec07c8b9f0416015c1de89890b1e202a02bc085001602bc37d80f9173e082c02b858f1365015e057873901f2021401e8243049609f43de82010ede15cc2b880f3018204f42398056840347cc86991ef101e39320dcd0530a9214dc62e41b19c4609fc7064137a1a60fac8b7403d807a01d407c80af010a002c09b8245262a1dbc36785710232379c38486931bc61f0c1de823305ae0cfc0ec8bcc826f002c05780f9007a01d439c80f3023e4ba42b9825f25761a5c16889f10566040c09b87c708ca0c84084c6830d7a1adc25886a11ca5040e0848f10807b03e40578b9f0e7203cc042820b001609f437d86f50dfa040c122809b0dba1dbc08c8de7007a13ac37e83bd01823d3c5b08306807b3c4486991ef007a45ba081c0af001603e437e827d0e7203cc08f857304be4aec15689f10206119409bd1cb1e064edc89841038e7203cc15c811f0ae64aec4f88309116622bc1128857255e139c7ae810302121a0c25893d11f0e3d92084d1f3276e44ea081d00f227d015e08188b306063d3471680571461040e94d88f50fa6080420c90d3007300e423d403d807a096a07cc00b015e1d7c04282db0572091408f40af902e02bc07c8085048620f416b82b881f302bc40b800b1052378c5b640db9bc62502057c817010a002c0578243019b0b6c15c40af8d9220a46f180918d5a082c39a9016811b17142eb93a2810b02140578727015e023416a808d1052002c05780910622028c0818253076e0c2c17d4091811a20a4042800b012202ba051cd0f199a124c2d8409186221cd4185857d05f62232046c085015e002c04687350e620ba417083990571023600580af0d92023404880750e06069c24386970145024604680db0122121c6874091811a09f406d8829010a02bc005849d090e392c04886950d2e1bfc6f180f90572335c1dd81a1084e0b7c09b4091811a002c05780851052047c24387310122025c04d827d0212036c3d682d30d9219ec26686a3036a0ae4225848f04a214141f683010372119406691c5238e11e47aa408d9052021400580af0d92023415581a7111a06c2155c08d001602144148b9d0dfe0234005808510522e7427d84e30f5a02bc39a84cd05d615f415c844f16ea2e0412881ff09b506c639a857c811b20a4042800b015e1b2404680750e06069c34b8de305724e441dd849d01460b7c28289dd0eb2141a046c2d3001602340d886ff09fa159427b8081010a192c0578731112223642c4934f0c5506c6046811904fa20a43de800b015e1b24380869703621b52046c27d01e6002c05786c904b20aac5ae870109c613ec1f8800310ba218c45a841f27b6023220fd10d227e107c7b144dba0e2408c6fe845320d9133639a8081041a2192261ccad1966333c29a8cde87331b2410486970d4904be09783c681f3121c07c8398896b508c46d41b1a0e21d64821408d811a06c47164487890e1d743ab9172890f45c43ac91f688df328481f43f19d923c546eb84531e21021604288168403435c10091ee81f3144418480cd11664a6c100908f21ae21c47a140db81b6133407c43999dce3b242ff8f1483733d34740917281474e4498a81b91ab60fc43e0868101463d32159d13f05063c52046d0fb1dce45cc17f8e2c810b0214063800b015e1d7c17482e10e52020404686fb0dfa0ef406082b300e211bc1048049193a3d3c12881b517021f543e783b70d3e28ac2e4813d1bf22e8c09b84b50732037c1f9842b0c0511be04280af00160b8434242b38016023437e80c1077a1bec057872901020214174875f0ec21c3412c821f04ba4dbc1df8c9d1e9e06d434f8a2b099204dc159813d08ba2bec5788bd5027e2f12046c0af010a0b840058761011a2e5415c408d815e)) (q (ReplayFast.packedGroup 6 0x11cc4ec87e9041a083c0d9844507f911ce513882d14461c2c4e784d7132e2b346c18a1688db1fa4aa34435933610d44ef446b8eca0afa21ac3af08020f621a0c3411e2d0e3e106820929920e3a1c0c82f012f025c5f7429ba8f201d206ad47f00e902060fe8080812f55d45e5408180360c441df80970bf626d404480d5023900a65e7802917f200b641d8bf280532f3c0fe8bf310722fec4da831d029a54bcab28bed0a6615cc2b8856b257a2f5c5f08be5125a11cc2788181161d008ea81807480374de400d86730cee19e433686671206006c5d6829a803711b4040953f0e2e20d4016885b005227bc38b8875140a17b403b881f0036008c04f80810c9211ac33b867908da199c5058435070228b43d692a30e321fa439690d913b6031c55b8e0108e628644e18763075e07b45b789a6886b00a451443818052206c4f7402d931e00a61c080290c661c5c42d86770cf2199c64c87190a661cb486c80c7084a4b0c4969277245a20cc21a89a28053264438b8865114e216c2f5801b0cee00b433c80290cce008c51e8a0f0e3217a439690d9125a031c2129277245a10d4a2d48a7810211b42558a3c90eb0204235897090cb209c4ff485b903e267440f89991329215e09f88d08e2f2eb438b48538806002a231c463001515be2fd856e906b02042b18729197d208685490b706a63e0a40fc46b126619dc333879d16fd1d6e0c0944c81a707ec069475586ae04720eac135171d022e0fe81d501151d3e0d9808728851d1631e8417130d1cfe0ac92d881a72434069443985ea1d6c3a5442b885610e236ec6dd2306462c39f918c8dbb1b743a7874523211b7636e91848e97484c3a5875524351d6e3a3875b2431207640e80f701fe3c1a40ecf59020a39b23a9c7490ea6486a3bac77505420a7c75247759d1e0a9480c443f86b642da100c64b040254dc314843f0e0518ee3ba88a6890318ec24048198c2654b235ecb0518a2307c67b86b117e91aa65ed8497072511fe23f86a886af038c7b543558d7a2a2c547903d15510d067e1835506ae0d047c246bd903e1af4659854d199d203e05688148fef1e1439047f3a62e2fc47248cf282c3363c3ea4089811205823f6c3c90f2a3da236ac5f70da91f86318862f07251f4e31a89b0839f0cdc0e783c68e67154439944ad8fc21e9425647c793122dca3e1d0d1069e46823e0c0872a25168e8058345201915be4ac819e890311fc2d186a90ade1e4c24047338ab62cf2390d48f249226da342cb810d0a2dfa38ac79519391bcea0d953086370c6c1d841238aea048a01ec55b00791ba62a28c7a8dbb1cec8c346d58f5e4aaa366c5f3079255fc0b346c190323042329c65314011a2e31a868a81231c9c04846a581ea214a0a2c27f0289034607b80d08d1b173435244e7853a1a321d5c31b09cd0e9e29a83a6859b0eac16644c388de130a35ec0f310410d561aa8a90806700cc6ed46a98bee330a0dac7ab03690f263d583c8886b19e44f343d3886a0f4a2dbc1a90b6d0db6200836c8923112c248415d8b160572352c5c10fed16ee32685ba8d43174c43a468d9ac232d2008cca500211a161df8a5e8d030c6c6c64669a6262b2a32dca3924ad180e077808116b517fe3f692828baf4c54a658c7c8b6308bc607457982aa076a2b2c1f925bd0c2e14e830a8a2f1ab43b74511862a141e2b8876e89f32e2c64144eb8866290a190c32117060202274c2372925139e2b88ba089b733a40e644878b0618dc490447b8dd218e43fe443f8d92260221cc3c1059a16f2215c3c1075616f220fc2530fa9106624e842287f333043b443d988520f621d3c4730c6a0e9a1f8c44526c50fb60d4865a867710fc19d43eb884201d21bcc5ed06f10ed63fe8e61092d0e9e24a895a86f318d409f847306f22b0a1ccc15913610cfe0d48c188643112c35141038856040a042c63701090c2e15190ae861334c41448d70860f1ccc9ad42fb87824182010c1ad0042008cab94021835a55cc1948013004201744f942d1979e301457742cf978a0e9460342cd874e2b6a165c4e110290ace7928e6302024622156c2d705b207ca155cd6520ba0d9c805425ba08a3a740808dfe847b293453f8a3f14ca0ed4543410382064f746084225966610e460742018b0a216a081caf7020504de743834f1df504ae1a791b4820f4ce45c64103a7be2c8a06dc5472a21021631c839280cf37545fe8e20806f029401b403d8a9e29ea005c085007a0b34005405783620302005c03d010a0b640818085007a0b8c17382d90416002c033812b020e090c1de937910221a8c2e385d70d2a1a4c37d84cb00ea42cc06d805719461f046314107807a021417382e300ce097c09580850416002c34b83bd26f2188a033c085007a0b64083825f010a04dc01e82e70ede0b8c86c806704022a6c11e88688403021401e82e305ce4364005820b13720edc11982d904024ac498683f3131a08940ff80ef03c6074c31f8de30e121b343658577102a25da112cb810bb625ea100c6f51e9e1bf407c8b81213215da09bc085007a0b9c171883480cf021401e82d9020e019a095c83d1039019e042803d05b2040c071808105c6082c00580670d461a5c12f4067810a00f416c810300ce0ef2081c2450571019e042803d05c60b9c86c80e3010203cc16c8067041604dc095825f102e) (q (ReplayFast.packedGroup 6 0x3ca23ddc27d0f75272e13e89ca861f0c3c03a49bd937a01d24dcc9b900e9284e13e8f78941f3a3403a46818d0201d2506c27d15a5282e13e8b8691b709f446d426784fa099a4f1c27d13c5269e4d380748b2f09f42cb401184fa0042199c27d0665281e13e8aa688ab09f422a4a05aa2601d236bc27d0dad26864d08074940354f403a49ff84fa4c2a0d3c27d034d0c3618680748b4b169403a417b82f601d24fdd37700e927e662d8074926b24d403a49f5aa0e01d24f9c27d293d27c613e94d293df2cac03a4995932a01d221dc43b00e927b613e8dde93d309f498649e7a4ca01d24f0c27d25311c1613e87048def1bdc03a421f843e01d2158c2b100e90aa61548074854f0a9c03a426f84de01d237ac6f500e91c1e13e87068e1309f4384427b84fa09ea37fc6ff00e91bee37d807484e709cc03a49bb960e01dc65d431785063c3a15dd01f062e094415d44918be612444c344219a46341c4f08b4b08422d245804421991a27845a589bb00ea341404b840f001610846258d231a0e20a43d68a1f1386161c67886b11422302a4f0cd05137601d46468097081e002c2108c4b1a46341c41487ad143e1c2c6058e3116022b3467889df8b0e0c824eec4050015276e2068c12937732344dd8f371a0526ee04b8c8d081a002c211c27d084620fe24e88168dd710a441f86ea8e5b205ca9388288cdb099440b430b93760c2c39646498cda0d1433b4581869e1c5c15185808a5b192429649d99f163e141bd8f7e93ab06f445e879301a73274283401b8036034a045c01b01151d1600d87448903006c24047ed80361fb24e9c01b24651f1e00d87c68e27006c38946cd80361b32083c01b020d086e00d821a81f3006c07c4809803620222c7c01b0b1d143600d850c939f006c9b949cb8036418a4e3c01b13f1271600d89f29253006c4944941803625024e1c01b2041270600d9588937b006c7a749b9803638920b3c01b02cd26d600d95509353006c6c449158036245243ec01b10f91a8600d86a08c47006c31146a380361a8a248c01b09211f8e00d87e2934f006c5d249a580364d32411c01b1045119e00d846681b3006c06c49a3803627124b3c01b12cd268600d8c488bab006c2ea43ad80360eb24cec01b269d266e00d92c09333006ca504997803652124cac01b28f5035e00d80d68377006c0dd4125803604920b4c01b02d11cae00d872a8de3006c37844178036105a4c4c01b1311236600d88d89327006c95449918036492a4c7c01b24b1250e00d8942931b006c92d467b803619ea017c01b005d1f463e883bc8f8b10843e2453faa4a317c63c853f1919260600d85dd13f2079c92345a39302274c2d149819eda3dbc1a18f6692f71a4c427448394f2120c540496392c634aa278cb6b09e225624bbc9771e1a0d4477a497786860d7478049719b4e36b46a74963850635ca4adcd2d151214541a183450e0513c61af835309e125665be89d6926f378c4144921803655fc5d2490d80ea108c98a4903803619c400c9579290a21d247bcd2f1ade0a546c547039f020a0c73a46758036502c38186750d9225023bac7751549234656888f5050a0a4444a44e791a223d41a284e71f4123d65bd8ed291a32bb41428291068a3b8a45ac4b105fd21964328ad0914f2b4442d8345103d21d63388e0329711f063e0887523360d4c8f148758f820d7c1a291c090cb216c1a391931e560a0c8a6485ba2b63bfc141912c906b0d1477f481f95da3eb23e0d0031f9e0d1c7ee45a98be616a2396d0df13760a548bf47179a86456c14a8efe8dfb15fc1aa9198897b17cca15893d097a1d8a33cd33728d119de33b8f808ce719cc85346779f260a4473a4673a1e20a44760466d8cda0d3c1ad93a70516449a336cac105163e941a18fa28cd335ec6be862a8ccf070c50446538c56373440a85cd0faa1e62324c2950546464c1a8915a8a5b14b475f83510b030a5c771452d9e560a5c77944f1a706453a084c52d09e2042429d8545199d0426084852da8c214b42a18547153114b6a308a970ab63312278ccdf13c2154466344c780220cca239d0f3053a3b0a236d11f1db110d6880918108a6462a165c019115a260c301420d8cd24c6c85b402b808e131a013c01b108606dca42401988e6006421a89f5004e268416992250ca5009e00c84f1132611cc21a89f5137a009c01585f3004e083410482d30ca61eb416589d5247e11b4280c1c3084201d466587610f350b2e16589fa804f05544fd8501263e27a42f982d30ca6009c4ea82cb8e1656044e540278cea009c0d982cb27351406105820f07420e944e594c52b010b2e32587e9010e4a8c16544f185a60c4c00c843513ea082410583bf04ad10d600c8473105627ea20cc7c100e900661698473086a118c41c88271066006451d84191469006621a847308c60bd441c88271066082400c820b084228ec51a89df09e248943938bf7170a096428093011bf113c617a820d0412082c15d86fd141a13c412c876f01361c343928fb489e318c43d694d50ae615ac3ec8a071426179c28c892d0b6e48944d4443588e6209c419843514760b4c96689de886b11cc41c8827106628ec1698a35244a0f0c23988391066271c51a89a9080210d40d4901d0b01135e31783a3073111ce29689ed1382289c23989a5105a288c91282d288e7) (ReplayFast.packedGroup 6 0x17cc31d8487130e509c3c98795193a25b4040815b01960e8c134838101b60c5440d82f9160a4c7c67b810d0be611ec31e863b090e261c3c980190f2a32743b484c7055e23dc141827f1a55121e00c81c328a2332c13a899688f7043404080cb1036036c1d1815b05f22c1498f8cf70be60e0418a842d07fe276c80e88e511ce23a430592770dde21ecaa180c708f6261c09a81c3286a05da23dc01907fe1e143c9879508f6327428880c0885f206c58243b1893a09a21c1c5f3082e261a1c0c08106f320c421042f9a08e0436040882d27ea036e040826910624b342104081821a10b4686826908aa11141bc842105f2020438386e1106e45fc1ba8d0881030de421082f9085a032c4ed8b63021a3434134844506f238ec06d8aad003220a41c0808116050e060658019209a33d423385f31436261c8ff8cb681b70de421082f9021a343422a8269036610b406583ff13b6407447288e70c02182493b80db120a53b4aa18ce119a6031c39a934486f309a41e1810d1a1a115439c9585206d077e32c82ef07ae0bca086c269021a2ab43ff80cb077a20942108019062a077c2fb857307621dbc4b0871d193a24540da87cd19ea1e1467f8b0303fa4cea0efc7a502b6209421087ff077a04345568315036610b43238019027a0e041bc857103be1dbc3b88ce10e1a1c8c4d48495036a33d42c18881110e26145de922a86f306cc0868aad0ffe1e940ad80cb074604f41c0882508420ef418a842d0c8e0064060826b19c21254269853507062c0c1bc8cf50c7a17cc0da863b085e070c835942b130e11c434c8c9d0ed21b6c12c822718ae23244668905109a17f4277442f8c7a18ec5048ccb2a6e1b3c3844383a82e07f42df8cf48703178c2f68cf5282e2c0a135c3150ad61ca43b7410d8f4a0ffc0ad80cb0746209421087ff085a0bdc217901d11ca239c47586010c12182c93b88c70f1e241443595430706200c06380c919c2515c959813d0182153405c810d09e61b7c4ae41718386067a065c38101962b3c51d8b8504d5032e1c08bc91086289c0658269093a28ea065c38117e605c42438a2117662f2451e8b1b14760ffc1f58bbb113e1f7c1ec888504d613ac17a86ef0f5a54cc30a862501962f4c9a3888d17c61e142c88bdb0ada542a2c8c7df070228f458d8bc907fe18e458687fd14ce1b6c1d840cb82e20e042438a21147a2c6c5e483ff07d62eec44f888710f628ec3d695330c4a1854444890f07b20bd439c815512f2299c9b48a1917c62f6c2d38e5b01964bba243c381147a2c6c5e4886717e609ac1328bbb04d2227c0d487df110a1afc51d8381147a2c6c32395872b023a8c5e985df0be61e145f389b70c6e121c5ed859109a218fc7ba926094770e0451d4219843218949514a3d87022fcc1c08bc9147a20c404b4a3d8702289c5f98a3d244a2fc251ec3812a7528eeaa58bf094730c6400c821d25a6269a51acf95179128c6a35880a945315cca8c4a27870209aa433c3811792210e7ca80968703210c5e78bd10702210c5e7882b093a2f321c0c843070220064008bcc8abb17845f58e188703210c5e7838117a114f637881cc8703210c1c08b8515910e064338381108615745d7871124ee24b44218bcf04d218cc41792c3012e14cc29e8bc50e4a1d9c4e8c2b50edd14f62a2853d0a6e29945e08bc31eea0c6a2aed4ef2ad90e064218bcf0702210c2ae8bcf244a2f42433cbb91087210c4338bab093a2742511c0872a35219e41983c304d2288c17a8a271086219c2ae8019175620ec23280972b0a53bc39387e7176e1c443b7830f0ed2221c93b853326ca1bec465892d257a193c9618b5f17da179c56a822717ae24cc25d821a9447288c1e1826910ce1574419884307fe2eac41d809729de0c643938bb702b61da437586fb07422db2513c8670aba10a4511d57113a320cc5df48afa64a0f1a433c843175620ec9128096908720e472f480190562f3a3c3c14f13ed1d8e3c294190f0d157658b855d163d1d2e394948a822f19fc08b40f593a239c407a8eec8dbb1a5c196443983f6073217fcb3523260a4477941eda22e216c1488ee281c31b7421c87510e95033e48a87628143458c8b289251c5501d63418d16804f381c8338ea50486421cac882ff2049006e00c801b035a505c31e8a2303f6210c070864d03ae073401385c90bb605ac0f68a2900ea20541ed82690032006c0fd863d035a073401381ed1086265c0eb80e11446505c2e485db02d628a403a826f016501d600c8997014203cc39c8625194e137c51382690abe04744008075082a4ec412280cf0faa0b32067ca31019e446477291670a4e458a067c303115e22c44338847019d28c67ab8f5b1cda149c7a540cf819e000402d88731d8d28b699483bc90031d7ca6a82ef04962002513c63d07d6289c31d831d11f528a600c801b03f618f40d681cd004e07b418e8c20944f54dc3844a2383f60c7406f951a91c31e940ac88e1127509ae1358bf294430ea45e442bb8842366c5754075857601d250fd4e500e909f613e8a60828709f40a1467584fa19d2490c92100e916a613e85a8921b09f448644c784fa131a2ebc27d0bad12062408074840309f4100463b84fa18ea3f6c7ed00e92866802807486370c6c03a40bd84fa02f21d5c3ab00e912d613e84b48dc309f43704a1784fa)))) (q (q (ReplayFast.packedGroup 6 0xfe4ab742f785ee0dfe1bf83b1073a0be406583af01b610a446e813510762b341c483d1003253bc2488cfa87a30ec41ce80cb01b62b346c18a2a876338c41bf439d85f2366c41394ef1d250e2641982f885f708cc18882ee85f30bec1c487b101b6032c00c839d05f22b3473989df1f650be61ce842105f236621cec2f901b6032c1ce83b1159a3574a77838887630e24a778a2a873b0bec2f9958107130be417d80db078602040658ad9159a305413482f58a0a0bd474c42f985f60efc17d85fb24520be471882fb85f620b40408c1d0d860e06a7783bc86ff098c1de437d87120bba17dc3bd0102306c131d4ef1051036e13182fb04ca0ef406d8e3105f70bdc17c8b8501b50be60408e9885ef020417b839d18390bde04088331072308a131c2f701b62e1417c82631072315217cc83304c50bde13182f71066316217bc82704c7313c131881b18a1098e0408c0101b62e1481c8c4c81b7020406580db04c62b846008155189e20b46768c4d1b063112131c8331072209c06d808101962b8c6018c5318b231543dc8b472b023a8c2f987850ff6311a06dc08104c60bdc41c883301b63a646c183bc81b7099428280db18450bde131808105ee099460e850501b60e7217bc0811d320ef46c1826381960be417b826504c610c440d8a2b077a2c0c3fd87851d450be6040883b05f2302c04092cd1d310be6040882710660be441c80cb04ca2c241d7955d0f0a3a8c68a42f9982e09946804227844e548217bc08101962b6460a815519da3072135c34506b646ac5d190de84c7032c5828cf702aa33b468642278776281a086d2c90d2a1c2206dc63d03660be41f5408184d6098c113810d1072036c04083eb019620cc62a8ae30f5a17aca9986150c4a0bd4623862f209a04fc242887910f61e1435f8931111a164c961847129e214cc28142f580321eb4a9987e50fce161c46c8719046e086c18783191342126c24f876f043a00d417d857684d7089c086883901b602041f58833170a3152131c227021a02041f58c52844f043406d808101960e8c0ad842d07fe0c7c0d488b70e161bac4428887111220ec46988cb121e0f4491a837d0c0e1f643d085b90f4e54cc405870d0e6a246413192b50a35043606d80cb0746056c21683ff05ea0c7c0d4810d044e1c2c3758711155a0bf4442842111a656143ec83d0844f043417a80cb04d6089c21082f70e162c0a17bc0db021a1eb417a81a901960c7c1d1815b085a0ffc385889f07b2221444388890e921d7446988cb121e0f4491a86070fb216e4289880b0e6a3382086c2f501961c2c08642278102157c17a81a901960c7c06d83a3085a0ffc3d695330fb20f4446a88d711960fbc1be81e1044e031c39387bf043a0bba17ac26b01b602041f580cb0746056c00c8c4f15c220b4626931f0f5a31142f982f505ee1084ab795330b0e157c3c988d90e3226843b7821d006a08dc17dc96f04b10bde04083eb088d0bd604083eb0196313c1358ae10746056c98f8c45105a313406d81d706f207fc2f987ad003255bca9985870f261f9c46c8719134216cc10e8035046e51ac12c82ef0436053c24d8df884d7036c04083eb04d6313c4168b85189909ae065870b019604345c280da821b25ac68440db81020fac06583a307fe036c25688271036313a06dc08107d6032c06d8c510e16343206dc1d706e202041f5845101960e8c0ad842d07fe39cc4198c59063e06a4375871105ea2214443888911a6232c48783cd07a248d41be82610c0e16e411382eb05da031c38687290a3633ba040c081021a411c06d408187fe032c040882704d2043406d842d05ee17ac135883310761634317904d027e121443b887910f61e1493b86bf11d2550c2c98c13018e0bd424e8d130c0a288c02b42f784d2043424e8fe9010109ae134810d0102209c419883b05ee09ac24e8d1284d704340408833104e09a406d81b30c7a0be417d826b19dd0bee086808104d206cc31e82f91066209c2f580db05f60c542f9863d0c76006424387690ede509c4ea86db0a6611c466d86310a32134c48342fb81b60064134810d062a17cc31e863b090e06d438a88ba85f317cc00c864b08aa26ccab7871f082d0bde040826917164b34515410d81fa020441c895081fb20a4966826881b7020441c80cb085a036c4ed88e501fa043441d865d04d20bdc96683f119c90bde1d880fc821b0bdc07ec081104e3bdc07e8081085a032c06d89db11ca23b445283ff203a1804413865d0d220be40868e7285f320cc677410d8bf204f207ec081085a032c06d89db11ca49dcaa180c711da2294474887b07fe4074300882705f2043455c865d0d2203f457e945715e9043617c8081085a032c06d89db11ca49dcaa180c711da22941ff901d0c02209c0eb810d10761a4455a82bb197a491494a813885f3020421680cb01b6276c47292772a8623b445288e910f60ffc80e860107460dc40eb82f710760be415d80fd8bd64b0c07e891a85f311540ff958505f6111413442f788aa0434ac2885e821b124c04040db81020bdc55c849305ee217c22a95848103036c0868081085a032c1ff88311036108455782f713b6407447288e70c1249dc4829543018e032467192b328ae33541bf8cb8821b0e0418a80db05f20434040826901960e8c0ad801910362c1498f8cf70c7a) (q (ReplayFast.packedGroup 6 0x19340d692c901963f5400d836d0042070c0f48987127a52ec7e98015102a138439482ef0586269c3bc87930bba0f0428e91988043008447e436da0262a02192c63d035a193400c80cb02d20bc40fb82eb038617240b5812f0d5a3f543a283c10ebe4662042c5850c9a06b431e92c9003204e401e821d006a0ad406f80ef01d603942bb899709c20734a528815156e079c38080850b8e17cc92185ab091a005cac680998196466472e83c0810b16144c3877b0df640b44d3402b807a00d415a83eb010a026401585f7105102665a48816805719340d68109013200ac191ca11105107d67dc8367231100ae32681ad0212528c065833901f62e5c22788990af600ac8cc83c10f5a4bc433194f51c12176404a82cb24e500ae2278019038622b40fa85d9005504e60d68138821318f42f88fd48133313c64894a30842032c67a8099183a0ce418f842702120926227881682134cb48a982fd155902666488421035a032c224824902d6159455688ad03062c0c17e857b027e3ee2042c0850df602640848cf50c6a0c941918a1107790c8e1f58c4f192200640658c1d07460c8c581813f077a0db44de8f38864700645b3815f03f203ac072837e82131bec1f5821d056a006408480eb01ca0c8c19280fb02be07e41bfc6f128c50c9600c89c286471b6c1f584490aca0c8c39394eb0fca28e2191d4ab06462ba40dc8c82864710bca558a2b037318e406583ff0f1a133c6c84109835a2d9c06c92b701f71af440d80e3819630bc5748c090d62320a04cc099056a087406c86fb00320ef44de81b5134e327427440d98e4e37d2042c64d0db631b466983eb035a30f43ef80850c7a17c47ea881b105a33549128cd0813319340d6863d0be23f542c292c901de03ac07284e101b1021606583ff072602143c687fd12fe24243548af91692206c66a403d856a14cc0dc809901c603ec01e83250211036637d864d035a00642c283231346205406c877b24861b544d34325871214cc29780c0807b0c9407d803d010202640dc85331eea10842ac854706fe10b42b08b3686ff3a444188ce0864b038c07d809906fe2a6207dc03d013206e407d83c50ab60c947ba883308510f1607d8099037214cc15a810901320dfe7ba80a282732d9c0fc80eb01ca14f207dc0e3007a06e429980fb0a5e03bc9d4813881f7038c01e8081013206e407d83ef0ac21ccc52840fb81c600f40408f7507b1038e01e8081013206e429982b501c603ec2a8854f06fe37bc3b78a5486ff138c04c81b9064b14cc15a810881f7038c2718099037214cc15a80fb06fe37bc084c76f021103ee15a85330372154c24940e3807a020404c853301c603ec2a6853b166e32ac297813c81f7026401e80e3010214cc15a837f155a2a3c29a8a9f1132206c24340e38aa2152407d403d8372026419280e3007a120a071c0e31502154c21040e38aa2153c541403d81c60de42b0803d18dd0de621886e91505038e2108c6d0ac210c204cc1b9056a038c1e2837918da3dd49ea853f1922006406583eb143602646178c8315d21ac42568c0886f3038c1e28533056a02042428b3b169a3dd41bc43c581c606e429982b509c6120404083c50842152c242853307f2527459b448181c606e429982b50902317c2a584938ede1082240c0e3037214cc1e284210a72527463c40e3837214cc15a848501c61dbc2a4854f0a6e14cc2408081167252745a144818a92153c299948d293a31821ecc833167d038e07183c583720c9629989d081c7006415a8533090a0fac0dc821d0196124c0718121023e0bc417781fd00e20aec1108081064a055464b8c31192a19043858b8b18de17cc60593cd0b0a12049ea839081c7088407183c507d60064065808107b2325c6188a1b13f2321415d86b1181612b640b844b1079124e15a8533037215542a1849301c6130404084ac8983150c299848510762cb2249c493107612b64178c7e89274ea492e805488f7262491f43ef87de156c2ab8b3887df293c2aa8a5487a3061c0ff41b983721ca41e8881683730f4415a847b03720fbc060853713f90fbe1f7853701810fbe06080810a6615444198aa3090a2d120dcc3d108f603040dc81dd98f2338440d8ce283730f441f5870d0a660ad429d84d3092206e46488c93185e2a043ed8639090a2cbc0d494e307de031c0ee86430b69124615a8081090e206c55684851699121e5a78aaf090b037c610447b87a23dd440b44478b0a17cc3c389c6813307f404c4431886231e42a38a808863156c2a18a7c885b0e742a3837e8853339c2a28ab287e30f641f883f9871214e41ce43f1a91a150c63443d98842523463743d18e4e1cd41e886ff0d26130c446882887a31c9c39a801901960c844b389c307a20f641f88c310c22325a1f8c0cb07e230246ca8c2e87e3150c63f8c2b0e16301a1eccb2f165a150c59843d18e6a1c9c00c89c3078a1a8c1748533056a02041e883d9073a151c1bf83ef8136047a1ecc54310662d121e8cb5108410f1629f83b1810213021cecb41010231e21c4cb3b010231b21bfca5301022a0217cc3c50f310bde8518fab069e44aa17ad0931efe0d4c84640dba26a47741488f0881030be406d83c304d20bdc1bf808105e90be617b837f07120be406d83c30102032c1348c17159a2b7441385fb184a141439395850632) (ReplayFast.packedGroup 6 0xf0206fc01b003e0fac96f83c7267249ec0b240d981b20d9c7cd8e870f523fda067c0cf21d642fc1a98f8e81b33c9490b87a92225033e19291b9069e3fea04ad015005741641a890848037007c00d88171052113c6cf8d92803700ac00f801b007a00d415a80190df6270c1de89bd0032270c0608631077a03bc06f868d012a0b8c1738b0b02d21dbc2e48ea702c22c842bb87850496178499e84710fba348204ac3bd0182039407780df00320964059927b1616041c0b485c9012a2c843e687f7128902ce12c80190aee26ac2fb84bf138d00ae00f801b043a00d415a801928a64cfc5b3925f03e617242ec85db089e205c37a86fb00560f043e687852976030409c82ef04b232743af8793164201042628721128900ae00f81f3089e497c2ed85c90fa2007c92f81f3089e205c37d85c9005618f404cc1610f3100ae00f933f0c9a06b492f81f3089e205c37a94bb0bb6172400d803d0db600640e68653026a134406083bd12421f3c3c9894502f22c8200fc64d007a087401a82b50032032c00f802b294602640df92b7016607e40fd81c30afe15ec4c1810901ce55e448083c11a221f342ed8ba7122a01bc34a802f012a1aba059c04b03f2092495b83c124e60bc42e485db2746475a04cc0ef01ca4d6401a803d003e00ac06f857b0096078c0f381eb0036193410e82b501960fac0fc81c7038602641618ca50c55026616580df01de15eca51864d0c421b2c96587ef0d2a1a4ca5280530fc201c412582ed100a0e7c04c87cd0bbe193c498887b0196141448d80858576366c4178aee8097032c0e191988057012c0f5804b01de1bd407284e103c600ac37d801f0c9a00d400c80cb07d6071c0e189010c4652ec329404b856a087406c802b0df61bd400f801b0c9a00f401a86db0032032c1f581ad038e070c8cc89010ebe52ec178865303d213441de847701f2033c042402b8df61bd400f801b0c9a087401a80190056012c227844303d207940f58b67038e070c1e08983137a03ec31294bb016605741258235005e014c84080ea82bb1bd40258443089e193400d801f005607940f58b67038e070c07d87ef0cd652ec1e08019137a00f410e8035056a032c17782590ebe0e0c02087cd0bee057207dc3c10df600f410e82b50032032c09c82ef0e4632741c187830f0a03ea09cc3c1007a00640658237134e1e0c3c2879301f72c840bf8fe915e1012e01586fb0dea007c00d864d007a087415a86db003203ec0d681f9038e070c1e08983244a012c09c8237049608d44d385890f0618ac3c984d109c200544e0869f267a021209cc2ed05d633642c48524809700ac15a821d003e1bec0fc83c1003226f491281c3038e06b41f586f50036193401e803501961fbc335813905da0bac12c875f0706079c165804b012a05760608945164206c439091af06a2438a09cc1f907824894a5d824b046a04e41738ea724e504e691287ef0cd6070c07d864d00320bc40f382cb00a603ac25284bb0edd03ae0678b530bee1222015c2b5043a11240b586fb003e0064939802b04660bb2015c2e71091007e10e82b50032007c075844902d60e1c17681390df632742c48781038e00aa09cc32301d7007c00d803d07d603aa07dc72918d503aeabb864d0db63f4c1e38337067204bc0d681f9038e005c33894a30f021dfc1e0862b264a489493a84d124da16ac042c7e101822c840d889072579007e3268035056a02141f583c7067207e40fd81c7003e005c33894a30f024c940779457013e097a042c3eb089205ac11f864d0032091c0d681c724e64b240c180e509c218ac3c0867b134e24da015c2ed05d6078c44b4021a0923a8407b8f3e80370084015801b006a49bc0af84890c9a006422784430892129c5b3813901de072404281330c06024c029408586720f1c335877f02ba17ec1de4021803600ac04280df01d6113c224802081d703ac015801b010a0fac0d680df01de15dc072864d007a00d415a86db019603ec123817d06fe05ac4b988ad038e4b24270862b0fb21e0419e80171bf200141598a99155a29040dc8a7e85670acc0808ebb06ce3a1a1bfc95f004105f6075802b003602141f580df01de15dc01e8035056a032c858918906ce1fcc7dc8a11066d03ee075802b003602140d680df01de15dc01e80fb25be07c401085c9210a55bc3f940e381c6324207dc0fb01d600ac00d808507d6037c0778577091200f410e8035056a032c0e381c303ce4664165805304960bb4364817d0e4e10841b6832523121d6490b436da1ca1d64858432586a20d9c7e542c38c5619a46d883511b8905f60d680210fde16ec1cf40fb81d600ac00d808501be03bc2bb803d006a233c010816b0f6a22b4508809881d700ac00d8085035a039407580ef01be12243269579194a1a4c3cc890329461dec27092250c5600840e38972810b006c01582b501960fac0d692b7010a07ec5cb811d252203ec0388153192232dc6698cf516060ea40be4085835a0fac00d802b007a087401a82b501960084227889901b207dc17581f30aee04bc0e186fd0496001407a8a8114ea2ed4538402187d6032c1b680fb192232dc6698cf5083a2c0a00dc02b007a087401a82b500320fac31e8139010a0c94227801b0be60ef200dc2b5006a087401e83eb003218f409c802b010a0c94224844f0b0a))) (q (ReplayFast.packedGroup 6 0x3dd440b832112ce1bdc4c4801f10161f9419c8629025620a44a0863f13861ffc01e821d006a0ad406582ef20a22db410d850d19ba55e42ec89f709f604cc1ab804b014604dc04a80a6803f00d400d8f75102e192c00c86ff112216243518807064220a401d8783006e13fc65789670c7e073401e82b513861bdc4c48091003e02943de84e3043a032c3e685c507a203cc03780d900be1d640fa405fa42e0d9c7fb403b806a00f400d86ff00323dd440b832112ce0ad44e186f713121a8c048801f014a22442c4880705d218fc325882909c608743be8467077e096402f81cd09fe07fc65780f3007601be75d90a121620db41c6403b8036138c01e82b5019604dc053803b10c2000a02fc63f0c4e266c281805f00de498a052c0cb23323f4c052401f8032205c4488589100e18fc32584f70c5600dc0d78fe504ae205c398864b10521f2c00f8258806f0f7c991402b8efa337200fc4510e6a018c2ee818916e1006e01e80350032007c37d802b00361c9c64e875f0efa1dfc01b80cb077a03040da87cd0bee12240d88ff321c60d9c90740378056007c37d8019003632743be87810b121ca4393812d077a2f640da85c30bf64c1c369816280370ad410e802b006e026400d83eb066d02661c3838505d9006e01580f70efe1e0400d80991016039204cc099005603dc3bf878110260ef204cc02b01ee1e0400f801b2b0a03940da809881cb0f542284099805603dc3be801f01321dfc3e685f7091200dc2fd80e50f02561400d83eb0213040c02b90768133007c01580f70f0256143be801b007a00d406583eb013103de01b802b003e1bec10e82b50032269c35a8b1c814b02947c790eb06be4322052c0a51ff60d747ec40a586b60d9c8ed4099820611449048fed06ce437201bc02b003e1bec37a8019006e1c9c4c4847b29de25544054037803e00ac1de86fb003226f43ea83b70be6213a015c035056a042412f83eb056a00d408494fd003e1bd437d802b0ebe026405280e50256042439c801b043a00d415a8103006e114407b412b8032262451840e5803e1d7c37d86f50036087415a801901f60fac17882ef01ca04aa052c0a503fa029400f802b0ebe1bec37a801b0032057400c864b1312202c02283d11e362362052c02b013204245c4801f28d65354052415f832a04640ff41098132007c015875f0df61bd401a8019019604240af898910162e04a359243032a24020afc109003e00640aec3bd137a02920a2c0191312202c5b692428213026400f802b0ebe1bec37a80350032032c08483bd04c6262440583c124862402084c3eb0132007c015875f0df61bd400d821d056a00644de8109101651ac09c81fe82130fac04c801f00561d7c37d86f50036087401a82b50032032c09c81ff0b460eec125907e81cb0df417840a597020ef204cc0e5003e00ac3af86fb0dea006c10e8035056a00641f581c30212053404c825929fa029401b40998196063c0c88099112504260e183eb01ca007c015875f0df61bd439c801b043a00d415a80190212011c9fb8139013e412c74a90091b4a413a09cc11105e20bbc17d812b814a1142084c0e50056007c3af86fb0dea00d415a801902122624405858f04b104260e183eb0036087401a82b5006e0ad401a94fc806f114408190af1c5e3ba488e917d04b600da072c01f00561d7c37d86f50e72006c10e8035056a00641f581c301ca096411980a508a2040c07bc25b1d3a40c49db907881cb070c3af8047003203940c7824b05da0bbc0888df9097e086c22883bb0779039600c80cb04ae4a2c052810308a22de2052c9890b1e202a030c98f07f900ae01e82b50196018401580a5014f455c1a78fb8814b00ac065803d00c204dc0528f77069e4162052c02b006a00f406580612332007c39c801b0076223c4588303012b03cc08081ff032a001201dc0cb07fe2d64095843a805700d401e8061003e00ac1f58ca50dea1ce410e82b5217e3aec8508d7d216243947c7803b0ede1c9ca5d9015037e071c2928f4501ee21cc9d7885d21224abc17280a707964372030c1c300560c9c00f83eb194a1e1437d86f5007a00d415a80190ede1c9c64e94bb077a1e4c51590152092007c15a876f0e4e03041de86f50e7200f410e86db003201840b98edb1e4604f40a280f90992092c7664061803e0ad43b78729038207240e1801b007a018407980f71e7e359c42a80ad2775018600f82b50ede1c9c0e081c9038604d401e806110961242030c739060a21a445989e7253614945ac8dc28057032c01a803d019e00ac0e19014805700d401e80cb0056033a025cebb214242c487290e9014a018200fc8170096039400f803d006a039c04a402b838600aa04ac0cb019e070c04a40e7a6a21f2c6c9404b81ca007c01e80350196012c4ba40e581ca20a42f9810881cb039ca519579102e20a408489b3111a171431280e52889042640b8d93105103ee08a81fe81cf475c34980e681d71ee41cf40e7902e20a439a888d0ae90396a6b857e81bf037c87083532179037e1b3834f235902ce7e38f8b06a23fc200fc3eb003e528c93c8019102e20a43898d0b126d007e1f594a30671006e00f801b0166528c1f592df067102ce00d801f006a0ad406f83eb048e4b7c1e38337067204bc012933902ca1dfc48582e301de15dca3182570166) (q (ReplayFast.packedGroup 6 0x27fc0248791019627a400280a5033e090c13480790efa01d41eb8027016e1ef4a15849d077606e40ee829d03ce1d4433f86a717221adc02c89471bb2374c285837b0455079e74481271e39077640b8a2b0e721da417081dd00b21b8c7dd9159270204fc74c8ad683bb38cc6f0867f14d506e60cf89e90f22029412180790efa09a403a83d7016e27fc24e942b0f7a009c0028049019607740dc90ff21fa1d3427689251c25077614e8e771d96049e22e8a2b027e2bc203ac9e90f2201e43be8074804f09a40cf8243014a27fc00a879113d22c4c1eb8027016f07740f3402793fe27a43c881f304d2067c12180050092032c3de942b093a009c70d8ecf22223e7488a810109621d64515813f00fd009e0cf83bb04d227fc00a89e90f221274a1581f307ae2c4c05280050092032c0138e591be238fc1bd845d145604fc56b4079ab0650aca444027840627fc00a89e90f2207cc13483d716260f0c0028031019601640138ffd1e4e46ec908920b02020dec09384690452226c4508bb111e624ac42c832f016e01e432a813f08f9009e4ff80150d3627a43c881f304d20f5c58983c3000a0124018926b11362ec403d8f211fea46cc903810106f6049c1978773004e071c66e407ba4d6228c49388a110b21a9c02c86830962114c35c87d700f507ce0cf8243000a27fc0248791037207b671a91812202462c21a80b9116907760ee83c0817f36a438d4075833e090c00289ff009200c43c88075037207b488f81f3052211cc34484ed22423874353894f0e9a12c405f41f3800a1e440dc911f040e067c12189ff009227a440f8e352202462c09384b100b21a0c05a926a80eb07cc14e828300ea040471341f383ca37747908ecf1e4e12c434186a70eb229120eec5c72a01067e0028ad10f2227a434d8209033e09a41eb88750f8d012e36c804b13c1067e00289ff15a201240cbc81704ba0b6c3b440a5832e17ec0524197832e27a44ff8049033e176c3c88b8103cd065e3c889e9077e07740cb81e7a8521e620eec3bf24724e743cc4005800a079c07ac79113fe0054009869b03e900164f4879103c60014134805fa59a0ef2002cca5247207cc0e385970ef6050c4ff8791009227a40f1869b005603d4134800507fa110c0ff927b25d100164ff804913d21e440f189c9247207cc0e385970ef656146528143002619ac3bc80f5284e1ef41cb80cb0f0a017c12e87cb000903d601b85710c9a07fa002c9c90a0613243b78619094a0b842ee92e902a6028409e81dd01ea00120eec5570a820772050c0cb14fe2ac411f89b1263e18bc556405f89c61ce43c8824305b60b6405092e903fe193401b881d14fe2ac410e805f027e08fe524881b148d08767ac800523a2476406191d483e71e444ff801500261a6c0fa81f283c7078c3838a17135a55e20fac63f12061c220f9d23913d207320f3c5970ef21eec5c0879883cb0a14239846d1dba1a3c6e740758506447c8a590f91c4e1d6403a41e3a972069a0dcc9e91cf6032c77881e30efa3b8c1a28ee504863bbc0dc8ec483c7165c31e9582837309443c88dd10d1e3baa0cac51f0da506461f286d68007000c4ab413992ee04e20c7d277125a222448785190b5e48820c4cdbd1b7e17720c1d05720220d3c7b9417d8ad223ba0b9c82f166505a62ba873682c7058c0b4916722b60d147de416982d205cc1a28fbf0e763eea0b9d1650e7645a20b4d15d0e7645620b1c1630e821d447ff91bd068a477a0b1d1e102c60d147fe87472001058e8dd8747237d0576258807e82970efc675412f82d604ba0a3c7810fdd04e675883471d8104de12b83c1031e0962095c7cb0b361e62001c8630005044e73d834f1dc503de60786c11811039606583ff07d9037e41080df1f620d447e040df869e351a059c0df016503660658ae91922473c64140a58bea1e6204ac2ab283e3df2048c54b18bd017e7eb8e7f1fb611e4799403d835a10e201dc62f15de31942aa801e806b032c1ff878d0c6e0ed200fd2c3122e1cfa00dc01b1eea20a400d8f75007600f427d801f006a063c023809102a20fac37b86ff043a0ad400c89110f2626e440b848b031e011c00c864b00be41f44e193f7030a00bc09c86d50651024600f8149007600d40c7801b007a1bdc37f8f750032205c4c4805f101641f43f288d9078255e41259050806b00ec00f8035031a064c048801b007a13dc27d8f75043a0ad400c814702961d5404a89b90b1202942be84cb0ba2058c3f28816814b052c0a384a113a6137437840958032469c2be849f13a626ba01ac035056a53f4048803b00361bfc7ba8035056a0f0412c82370032250440b4091807a007c00d86ff1eea205c02fc4f70032192c448873111b216240b1403d80363dd440b801f0386006c37b86ff1eea00f415a801913121a8c02f87e510160ba4037c1210042028a02fc01900361bfc37b89890c7e007c7ba889110161894281804f00be1684abc405f90521f3444685f31631012e4c483ce8077007c00d8f75007a00d406583eb0386012c4ba88410075012e00d8f75102e006c27b801f1eea18fc37b86ff03820064351804b076e20a2025c64b028a201c329403b8382070ca678781102e032c123864b006e4214832835d202900de27e8112803f006c37f8f750032205c414801f128208dc00d86ff0032) (ReplayFast.packedGroup 6 0xb5496843338cca525a104c2090d361a8a197cc89186a0cfc59943258e9a1d0c6b44323985a30d49938bfe8643104c203431786823f0a18ac24d0fa90c1667c87590ea50a7e14f8249881e092217dc2fb18ca102461342fb881e100461c42cd858205540ac8a4a853f2bbc55d8ad70e162b7a124c40115c504c6124813105320a7c6b842cb962a0b7c4d942c38812100460742b5856a295a160ca3f1466291a15ac2b5104e3c7a15ac7ff10d10ace2c2858b297d0aae3c882b085433f9422782ec850f09443ea42819a4a35041a98d3484fb35646e383531b6509ee6e08d5306a636ba124c249026109562788b6b12b20954141915f068a45aa12ac4f104aa3c32135c1c31995098e47b8963051209fc699425589e2275c1a28f00827304e44bb8eb2849334c41498d28848f45c414f90b0847f3aa474783511d2d022637885fb011108ee8e482911e0508ae02681ca8453267c114828f05424282114d149050e439a107c46b0571080e6f189148117080c149909c80d3274c034402980522f24014820f162e2f3c065800b011600a43198bd10fe24b3439394ef17722ebc205871108660c641879277178624b42d68691178a4d1c5e0420f80522f3c5e8882b244a2f32045c029041e022c58b902b1525022e0148bc9100200a45e4820f0032022c5e2856b0192558a045c029179e08a40458bc2845300a45e48bd10196002c107874f1772102c39383aa811700a45e48bcf17a21eb4065800b0ff2083c00c853704522f1c04585871592188c9618425125a4b3493b9407177108a6065800b0fea00a45e48bd1041e1c8418a872716d22f0210ecc9d0ed1083e0148a64814b02944c74029841e00a210cc2e10ed100a60149566841f2eac014c20f0052556a107c02917e600a424e80cb13ba2eea105c41108062efa014c83300524894a9a41b783f64d5a0c7c1ad173100a64198b1f00522f94a9a8725003208641f08bd7177e179c0808a6d0192158c5f085e9125a2e0c93b88b7176d032695186250e4a1d9c064852882034a8c31287250ad655843b380c9811a0402014c02917c254d439380cb093a2efc429830e805318c429b818f019229b441c802917f62b54ac2849d25861f645df85b71259063e0c783b32a862efc5638bb682cb06dc0b289a4840f1184005420385020c5a0fac66310e9029633780a483e70c7451441e3862a1d2a0ddc4c7003506e62f2873e8333094450540118022006a0bac27d00f9058e0d3801a811f0ccc00d408383fa023c041899103a10576107877d0cf50416105858e820320244e740ff8c2a185a07ac26d05dd030e00c81ad03de4c1c4e240a58cd619841898b1c80ff0af44f8931480eb09544b48a0080971de43cb40218042012c73381051e75012e07f92e08063087c160402791fe074a006c1bb07f500164f4869b13fe1e440248027014a3034006807f2b061dec0258075000a37c468c803103b901d63de8fbd03c6050c39c84e3032d00164f48791004e029403f8ba32b06012c0618671000a0e844ff8049019601d40d388a704d20f5c7f7823b06e6302c12e82db02c501d6025807f2b062e8c05287bd004e00141d089ff00921e4406589e90e72097407a84e3028601d44538ff51ffa040416c8a9d1e6903d6052873900961ef4013879113d203d47fa89251ff903d60528739009601fcac1877b001a1a6c60687bd0f2227a407a89251aaa3a1414180311f4d03d6025807f2b061dec006869b181a27a40dc8d570061030e3de8fcf1f92078c0a1873909c624947e6404b80fe560c3bd86711746003434d8c0d014a009c00283a113fe01243c880cb13d20d14025817503e6030c0d3807510b636d4080826907c60f5c315826b047611641d081c7033228fc56b811d06ee0b6488140c393d21e4401380a500fe2e8cac180cb000a0d1402581f302ea1ef439c80c3028601d48dd91b302020572061c9ff009200141d080a504ba1ce44f48791004e01fc5d1958301960d1402581f30ef600343de869b09c6080c14181f504d20f8c16d82d9018603d46e6816083e71ef48ad915503c6050c39c84e3124a4562025c07f174627fc024804b1c5101feac980a48097003434d8c0d004e27fc0248ba32b0638fc68e8dd30ef60a0c70f803187ea03d4315400d814a1ef400283a113fe01240188791019627a434d86130056165c02581e30286138c27b825d03e60d1403f800d1c5238f471c8dd30b320a0c72082db1c3d01fe1a284e30e7205d403f9159124a455203fc73909c6080c141810103ea0b6403f91b1236a3d4425786a480ff249403f84b3235d080e77e89251df107d68958925225107ce4ff8049000a0e8405289e90f22012c0f1825d0c26165c0a184f709c61ce43de876f05b6065c0dc81dd124a079e7d382831d0907766f482831b9506e67d582831d11065e7dd8deb124a3eda025c6130d3627a43c8802b004e00141d089ff0092032c02588a6818746ec71f91b322b646fc0618f528097082402583a1032d067e60583a50575029600287910f3202943c889e90f3250a4a538005074202de11994c480eb20d4745402780ea009c16d8269016e1b6c3b4883e816f27fc00a8b13000a0e843c88799297209ec1eb823b014b24cc16640758db6001406589e90d36139c4f4877d0f2201e2013c9ff009200141d0825c800b))))) (q (q (q (ReplayFast.packedGroup 6 0x34e10680df1a5a0d441a9870280bb1c1c02e869302c6284c367826281a300440b140ad902e127441440a9829607fa04cc423105100fe8a6803f1f5a070c054403f8f22451c1af913704a2389c01f8243049a452c03d90f880d33b841458f2a80cb001415e40258096006432580d101ae00943cc83c10b0a167c0a787b9089608cc032822505d6210411c8099132202b415c94e10c55019600c812b01ae034401283c10f3216140a7814904760194225859f009601a41ab80d280d3006409580d701a200941e087990b0a053c0a4823b00ca112c3dc859f0c96012c03480d381a627a41008a3681a708cc22587b901aa2654420839e80cb08cc22587b90c96520439389d306ae0192012c0d701a2012c00c87c9093a03ac07389e9121a175c51b82cb13da005401282790d26069c3bd904106621c2406981fe81cf034406b80eb009605c415c82430412039cac287270ede185407440f1822a2ada073c0d702e20344075804b01e2039a0b8c04b00320b2c138826f0ef6064451b86932af21a8c26688d9132e0b5c0b8419185961dec00c869b0486560c26688d9132e05c6251821a81e3034406b80eb0256012c00c82b9017e1a6c1288243009a0acc1048d93138607fc078877b100e560c177814906ad03c6325836d006e047a075c04b003218a40d789b30596119ca5f82b881cf0744a21861501ce0b2c15e40d781a2012c18983110b66093406b83750fce069c15f8171058e0b141648df681af09342d9831301a204ac02587990782167c19e40d1877e085a05fc2bf057a27a42d940ab8d26192c0d388db088a188a04cc0d701d501be189821c80bb187c6068ca528bd01561fa819105c200dc3b7404b80960efc15b81c103920154245825100ba37cc00d869304d2098c50992c9013206ea02ec04b056e0154023848b03861f24095801900ba0b7c1eb82dd04d208541378769138a205c1d8864b20fa1a742828997060a0c0202ec04b056e0154023848b03861f240958019020e0eec0c2805d0c964cbc35190d9259e2c542ee821505c2198434c8735076206ac03183f100dd017602a804703860064083804b056e092c1dd818504a2122c3e4812b0742205c05f80d105e61da43b7805d01560abc2b180f081a31e14391872905c2034441180210f260b3405040d18ebe018c50485dd1ac60fac9f140bf902e011c0e18019020e061403881c103921e1409a945103e6078c46f813d03be4c1c51582ad0e3a0b8422f81212a362d4c2ee85330ebe030427080570d161bcc05f8d3d1b0e03446a542ada0b60bca0efc7930f2a266464e81de80c337cc00d869300c209a202ac2b70382070c0e4804b00aa27a4134849d107e096415682631be6002496486930e12026618480990ede0f6c01b42ad855a0b640f0c11d11fa031643480810569015615b804b0f92006c02a82431be60b6c16b87690189015600d83eb056e070c02580cb07fe00641d08785026a0d241dd825904221a6c4e6836f117e49dc0f0881713421e4c983928d00a9078610493290a0a0ec418d82ef060a031c59881e118610c6e40382e906b5015600d83eb056e070c02580cb07fe0e843c281350776096410889cd2b060dbc3bd88bf11860604484835b018e0db440b8a2b0ee21da43948e470a661c34078839d063615c4990879f00a90db64d982e916290d6e175811d11fa1144ac280a28693006c15b81c30096006412c869b009a270c08388170ed22684174879301850ade2d9804b0626108a025c8290626012c15b8a2c8097085c1e081c30f32053c1198829062600641a4801b0d264d7c1348ccb009610f413a80d7073d0d2610b83c1038620a41898799003237cc504929704de265c0b683bc842f1e6410b893286130adc00d850104d1026600c80990e46057403040998626006404c80a507f9026604c897c80130024184827f050634a204ac6cf00361c2406582af07ba1a5c0e381c9012908162e98204868317ec1df957e867f056449f42c1858243841a690bc85830d8c1a491ac85570aac7068e11069a382a155c2ab1c860d8c71b42ab86920d4472a406580ca02ac176428d8f3616ca123c2471dd908f65438a6f15020a3416083a505562934385882b047a29cc54288690f5a262c051923f0b0e06d438c42ab90d20aac539952710bd0aae537828d05822a1c54083c310561ac42048a8514fe17cc43487ad1316028c00585872ade09a400d879306321c643b442a5aafe19ea146c28d150a2e14434428f888649ba146c7bd10bd09060658c83092e2ba211dc1ad10f9089622294c0840b4e8c1de417183fe1dd209dc225193d045e01480db881a0c8205cc5db02e2248a05ac3dd04d101ce2ab85450aa204f44fe84d90181019e97c8557292900e62de80db15a200e41278066807300e456885bd00e602d4148824121e902d61208ec680e700e43478ad10b7a01cc14882a522660aac898407395a216f47828ed505560a3c11d40519146249c44d88f30962253c372811680732b442de91371e16081414691c90196093c155806723a612c4341805123c627a41208fdd220e0164935889b016a23cc09d803880a30a348e482ab23a61a0c258828d2392032c12091070d4e014435d878b007201cc4784051896225244a688f310b2253c05c8050867b41f422582011fa10b562278811101a) (ReplayFast.packedGroup 6 0x2ccc0d4815503b610cc1dd8c0e818f15542e4862f1b3e07dc0fd80c7257a028c498893925fe01dc445886d096e1d644a5409ba65e00f441d882f186a00b458a862501360524728815108e20e6c29980cd1666053ca35813502d221145c541698f5a3f7a0a7c0cb03862e3c5c592bd108a24b409f927715de1c442d840cd805a05247288b15073614cc312815108e2026c065803d107620bc937812f15de070c5c780cd1715052604d932f019600f441d882f186a2c543ec90d90a9e05240e18b8f1716053c599926f15de077c09f8c0f144a561c632414f8352157439a8c7e82934cbc01e883b105e30d404d812f166606a458a87e521b2153c30a87890c62032c3ec870d2612303c1178aef258624b439a860d123104be3d68d9f0f99026e01e809b1ca2153c3c2932f019620ec4178c3505a62c543ec90d902922ccc937812e829306a4169873508ce24642ae8b8a825f2bbc0bf812988ce2e2a04dc2d3005a2c54312809b02a1033e34c879c807b1eb401e87cd0bf6033a01ec02d007a2c54312815105a6026a067c02d265e04a401e8b15073605b41d090d90f5a3f7c44687cd0b92033c44e83b10776038a067c0a30afa148c93983b10412036403b8c5e807b05b4094932f04d22c543f287d90f5a04bc01e8fdf111a1f340a785c9115a227468883551a16032c0a480ce825f4cbc0168e3124de257c28283b1185e3244597807b0bde10cc8d5403d85a600f404dc6990d4500f60b687cb1ca204a4169802d162a1f9431486150f5a4364325803d0b0e50a420b872b03861aac04d846f02d1026e8d384c5013615ea01ec16d0f9604a49978269005a2c543f287d90c4218543d690d90c96560c0a7803d014604bc35783bb0196038c4af8505011a0bf42138253063e454a01ec14f05a607ec01e9339260e26944fa412f819615fc1aa8193025e05ac0718505176a02320c9c1930bb905b609480cb005a2c543f286250fb21eb45b093b9076e1f545ba95830f3a172434c81511ca2053c456889d0afe0d547fc874d1e4613b4906414f876208246488c830bde00d2094d32f001628d40548285192102a6200808c80a302342008096805b02a400d800b00a24cbc13d808d0802025c054801b0016014413d932f011a1004202802c811b314c7bd405184f60b4c02886970d4501463d690d9162a1f94054827b05a618a430a801b00a207440e981290552002c3128621265e192c1408175050a023405181ff15de05b42c385f3029e2364355898082db533cabc928d111a009c17d8077055504a60c693b8811b02a48138051a1b22c543f280a904f60b4c00d86250f5a0ae417081290a66023429f805112c2223446c941d08fe1e72094cb150c521854054801b03a6074415c8129036e07f458a87e5015209ec169801b00161eb499794cf050205d41428c91186a2ccc577816d07423814168416d826a2ddc441887b058624c495e826f02da265c5c54129a1b202a400d82b9162a18a430a81d303a209ec0948b9d0dfe1332142c4090b950a06618827d992e102404b4129a1b20b8416d8128811b14ac046872a825309ec1698b150c5218943d682591f12011c0ff92731252172409483290a1e364a13dc0a9162a1f9486c801904f502a69978b1508aa002c08b8b1508aa436436886dd015109ee38f89a684cf0c845dc840b179d05d65e7882f179102a63d68675274617ec2e490d9162a1b440d386150b0e1c1c3148625265e510c0e98267260e175c08d82d5015104ae11a93f704b9010e00280cb025605d400280cb15a2010c5aa427984f20d7c1ae8f8284f310fc7e042718f262e3a076c04913e5039e07681fe81af035c073423f852a09fc73c421d81960b446028081157d07b647d803f16a9078e12c81e3138d079627f810c829316cc00c8cc9048601f4150407b8b9e032a028c37908621082021c35f043900fe1b8879104a2090c01f804300f60a4488f84732242014470e407b9d8a3bbc7758dd100a3016402892c680870a740f2403f8f2207b401f8f271e423774767804300f503ae5aa80cb029203ac01f8d1a82932d5411f8291050a052211fcb3506a623d201cc03910c907b60f68ef0840309f4140827b053a13b44b8839282933b8c77983531cf502462a7809080d30804034403991a200e40a48347053a0bfa0bac3dd02e908ee3249096825b04b41ea9455101905f6081845102f908e611f80ca80071a2427680030dd9089631f95550a1101a6339806905120a8c8a6421d966a0bfc01f8b2684030d7410042178ec602049f2420995d2020455e4123a9be048a100c35f0ced052e934841482571f04095829d0296238a0c8c191151104ae09589d68327106c93941518c7e1422026c04d1fbe1f340c98150812f00a404b41f380320f5c5b986230b8e0ccc3cc41e38a4212fc2bb41df8c5e178400f8aee83230644a5989eb1a860a741a2946883230a5414b8f0b06861c5a0b8c26907ba23ea0a5c14b06be0d148af414b9f820d1c7d8414995a2219444a828516ca23d2095c12b1e020d14786412b86be0d4c77a40eba3263ef41a9915a81d31e4400280cb007e03a457682851e423cac021835f15a209446ee82431d9e01ec79340e9800a00fc3c880cb1dbe2cd473c835f15a2094412181e4807f032c141829d007d039e1b38a2e81af0a5413f83671cf1)) (q (ReplayFast.packedGroup 6 0x17427f8cdd006e0e540b1809d016a032c1de8793022602cc14a8fb7014e3eec02a84791e5d02ce02f806f0d261b3c047863f042a0f9465283f500ba13fc66e83bd0f26044c02e806f07ea017c652821507ca1b3c0478037000a3e3c27f8f8d072a058c04e8f9100aa11e4796406f816a017c00280cb0166278c03787990227032c0448a2b027e037e5788e9f1d2501be02f8019077a1e543c9806f102d0276134805f000a0274757805d01be0f5c185845d07c639d40658019102e0ef40448af10ed204fc515863d0e460e0a06fce751a52032c36783f5042a023c1de83d707ca13fc04489ad024e3ada04ec0b500be001406580b3013a044a059c5810cf1027602e805f000a1b3c1fa8693042a023c652816307ba0f5c1f284ff0c7e00dc66e83bd04e228ac3b7822705b603dc04e8e7d1cee0dec741409d877a0224065834f027e280c22e8af080bb017c00280cb00ba349c6958d33069e0a5c69b8d3f07ba085202ec0cb00ba0a8c14a8dab1aa208541a783dd1b41017602f80050c3a19343078d73053a36043678215011e01741de83d70e7207340448d7903fe117407985711afe1dbc17082db1a8a21c46b5405f80be09a204ac019079217cc152405f80be0edc04e83bb0129027602f9029013a0f741f2878307d602cc75383eb07c60f5c0fb82190131027602f808907ba0f943c183eb0166027404c879103fe54740e381c3287a0f8c0659029173608042b58ca71abe37342e987cc8167006436786970dba16740b8409d80be0f5c1f5932f033240a40f082e10ed2205a04ac05f07ae026c1ee83e50f0600642ce809504ee05c204ac3d7265e03dc04d808907ca0f8c1ee80cb013a0c4c0b687690ede2e3c05980df0df228ac22e809515e205f409f87cd040a17343158d5f09a2159c0ba813c813b19f41eb809b06260f5c17082db01361ce499780f701121ef41ee80cb02da2e3c05980df013a28ac22e837b15e204fc7e68a6b1e6105f613a80cb07ae4cbc5c78a2b01120f7406f80b308ba2bc409f809b07d60f941f185f71b9a04f4268817505b61ca436989d90df214b20bac7690ede1b6c37c853302f203020b8cc9d122a4d6c33d416d87ae070c1f1816d1d4e07c20b6c3b707ae070c99780f707d60f740b680cb0472406c14a88f882db0b6412581e080bf017c414414b8036161400c8817077a06d42f9863d07d605b43e68b8f0ba60c640e087710ed2493c35087ef199206f440a814b032905b61de801b102e00640da8795134103de74c80f680673b2c0198f48812f025c0b5c175107628d20b4c3011815059e5e78c9f15de319463f8c89181e191403b85ed092a160c47041558826103464b408b81164e320a7c40d082631fc63986f318c905262068413191104be0b0869b076d042ea3b8997039503360e5909503a1031e34986cf0659031601a8aee8173114406240b19fd608f204ec2f5013a0d9c1a79104813b3e7c1a88f9681271e34648408996fe02241df856f019a02c404983130131024e5c08089077e1eac058819920de00640498991013a0d040658269017255e40b881908173059ca3740b1811241bc00c8093132202741df85fb033a0d041f580b105620a1c34d8e3102c2174c3d6845128561d14a37896d013502c605c80c7016103362e98b80818f0efc3bc93b881730fac1df85fb01120674065841f1c621eb47e9817c8163006c044906f0032024c4c880b128da00bc137841481630fac718833881130efc2fd80b9018e00641df81c3011205340e081c91f121eac2e985cd077e006408580cd0c5602c426f82031be5042eac18b7e819b1eb43d583b72af230dc13a8df2818f0efc0e1814d038207242fd80c7049e107c2e685d30f5a05846f180cd0c5653441f287c4819b053406383bf0032070c04485fb02c2378c12780b10519031e1df85fb017302e45c040c58206096c062409b805a205a028c08116ad00f663f8c73192222ac632403581023674104402d8f5a4b3c01e8421265e00d40b48b8b005a30c464b8051045e257c2828097063e49bc3c691ad08662cc2028c03d005a325c9978c31084200d40b48b8b05760edc04b83bb0d621412016c03d265e00b41d88050805b00f4997802d00a30144005402d807a10849378d9b106600d40b48b8b0bc218bc0168b150c4a4364065812f027e07ec051809b003e4af442281a1126211c4085887b02a2215c9988071099226ea04dc5330aa20e6c728403585a643642338b150fca00f42108b8b0f3a1e1401e8421005a2c54312932f0d32025c01a80a91066002c1d8815124de39446cd84d702fe06842a888a9156500d601e80970d322c543c2802d0c4a1f643d6932f1862325c140800b02a2394404d8b311702108431785830576125c01a817f12261394933409b992e108493782bb092e1ac435f8c43125e22a494a80a2807b00b458a8625007a20bc41d80c70f0a026c599926f15de03345c581490d3205d40a88e510a9e05fa0a4c2d30d45033606382d308ce436204dd0d905a6031c233803d1716031c3c2809b107620bc58a80cd18ca2dd41d0814915de298c09a921e829300f4417883b1716033463283bf16e90336063803d0f5a15545c08785107620bc577817f02e9031e997803d107620bc61a8b150c521eb40b48b8b076e22343e683a118ca17ec2aa8aef018e) (q (ReplayFast.packedGroup 6 0x1dc401b800901960e8402880df029628ac09f85e5002200e44b4813d007e03042b8856302a22a34268807702ee473c06c88770eb631fa01fc0090422032c1ff88c5144a024a01cc08901be28ac2f280cb027e0e84004821107fe15b44a980c1118a1e142ce80428023014401b814b1456022406f83a1001e1dc4004808116ae004401c87850b3a00fc2b68953008709444df403f806e052c51580cb001e1dc401c878d027e1da43868533001225a409e841d00ee03040bb856302a221dc43d84d1030224c495e944b19c100e62f280cb027e002410883ff06de231446180c1046215b442b8077027900de007800900961e440028037008600e40e181c716aa00fc0f685ab078200b40894039801e00e2021c037008600243c889330112003c002804b2b1e0634074821705fd010e0078769035a07e493782e903dd00fe004800f000a012c5aa80eb007e1c1201cc04b2b1d00de01b800f001200147224037801e00240218455001e0024002804b019600e4004812d1419003e189881700120c4c158845506ea20a2004c04b0012006c0078df28013003c004804b19950026004801b011e012c02e8df2802307ec54640098012003e0479034801300440d6864d006e003c047804b003201846f98009077a205c0e3811325922e3ca158271294a06ec33d84fb0a2e0962030c0370096019a008c037001e023c02583bd102e02240ff81c7037e004418e8df304c60024964825900c2044c033ca69047e28ba030c019171e529413881bb0a0e1ab433d40118096004201bc0370386006c047804b102e0c4c6654037809637cc047803700bb0c6440b40378386019a008c01b0abe1052007c00f0022012c0e1809d04a6332a008c08f077a003c12980a1009637cc00d82630376012c6f9801b04c60284652800f0f7a023c31f801110fe243440b8d2d03660f6c39c81e5006e26b43b7811314d20ba41728a2f04fe01747d44011809637cc00d8269009637cc00d80a104c61a4c00c81b30022029c0ae8060814f023c40b863f014219ac66e872312d9028600780a1011e012c06580a704a6035c53483bd011e2e3c08940a7801e012c04e40a18096029c10680a0814f094c007409d8036094c20a408f811e027405383191051029e04e80a18036012c6f9409d81fa023e025808f013a09ac025808f014223ec04e40a1813a09a432580a1259a034202ec04b0196029c02e8283052a3d02053c04b0196029c17b80b304260d3c14a8a6b1ced02ce7568479213d029e13f82831d563ae427a8ebc8143027401683d5011e012c06980ca813b012c00d808f0829026e225802c811f16cc22a837480d30ef4028c3132651003e00785b300a101562a9855108410146025800f00361052007c00f0096032c6f9851504c601a44ad805100a901a6025800f04d50156106827901ae0d7c381400f84d2003c02580cb0b7a015403487bd011e0254a938313043a14140cf83b1105e0e9404640958196037c1d280f6811f09a4189866c80d309a402583bd04ca10aa02ac04b001e16f406580670386071c03480550475019e025879a801f003c41488171bc619d2007c26900320c743b28761001e1a4c32d898f011e0ef4a078a8d077a022406f8ca50366006406581bb0022014431f83970d9a03e4515813d00ee019c3b592312331019e065807700ce15042ab83af239e3382047c6930c9600440a2400f8ec20c74134804b0032032c1db83bd247e38ec3d987b707aa0d644d4808f0386003a047c13901950236647808915d101be813825e80a30044349805080ab022417c4051a6be0254427404b80aa0fac028804b00bf026c414404b80de017c044804b084a014413080cb0a0a023c21082bb171604fc0468c970d6230c2046c5eb01960ffc046831f123e54a41e6408f80a21094025805f011201bc282826101960ffc04e8fb3011a20c441d831f011e2c0a04ec051084a012c02f808900de141413080cb07fe038c5c5882f15de30d418f808f879a235443d81b880fb141406583b101c601f441780c505a20cba03ec3b1060101be028844b102d012e028882900de113c16f907d05ae0154137863d00fa0a9c00c80890be61eb44d985870c521f9446c83390f9a012c0e681ff04b24d6c4d285d90265012e025865a80df014440b405f80a220a202ece691cca0d3c735405180aa017c028805d0be655bc0a5405d80be0144a0c805d07020f02028c05100aa006c1538a2c80a3017c751808900be01741d0805500fa006c15380cb0ed24ca416f82e105b609640388ea724e6040c06f8a2b01ee24ec43c86bf092e0144197405f80ba0e8402a826f00fa006c153801901960ffc3c2804b0ed24ca43b882df05c20b6c299805f0f3202240378fd3011e06b40fb932d1252054c4d5813d0142037c51580f712f204fc98f817f08ae21dc6278d0d0c020f4a047c055054e01f412c80cb0206057c0c1406f8f321f2cac0405f80aa006c15393290295017602a807d00360a9c654405584d20f5c02a82c91c7640d202ac05d077a017c02a804b00be01bc06380890d9e023c34980550386001400c80f904be095c04a82d92a3648c2037c05f000a199c02a405d80aa017c002826907ae4cbc1328e3b05b604da02ac26900be01541eb932f03e620a202ac05f00de1a4c367808f0c7e08541f28ca507ea) (ReplayFast.packedGroup 6 0x29c0848c9115de18c40568c35010a055c5994085812e04247288c910c62029c5778817105200ec325805f05a611340d6850501e20214abf8112810b03c440b805f089a14140d680971ca204246488631014e2bbc01d864b10520b4c04280d703f652bc08940f1812e04240568c35102e017c2268505063e029c1688c9101fe20a401d8d93136618943f28339024e021406b80f103f61262093d19b0e7a4672092caef19222ccc0d4857882274b0c498887b0bd6007c48f8b8b026a1d12084c0ad01cb03fc083800881c3048c00440d7902e20a401d8d930f5a002406b89b3247e1f943ea95811a16141404b80a901fe03841428315186a039418f91b481af205c414803b1b26044c08480d70b6637ca091c0a9012d044e40b88290076364c3d683150136042616f805e8077205c728810904ca141404b88290be617dc2fd85df001200ec7d9840f021604fc48f88790d7e2c9465b883b1b6d042e6cd8b028213025c41485f30bee00240548281050a0bec27c80fd192100ee41485f30bee17ec2ef803b01fd029e07f8009015a029c083c28502d5029e056881700be041c27c80ff1ca232442a780a7186a06a4648882900be10940ed815b1c621412083c829102e0b4c0a6941908ce023c4d940ff81fe02b461840ff84fa002207ec72106ca2892042c82900fa1f2c0428b8b003218f441487950b0a03a407e87ad0c9600e44a040fd88ce20a2042c829077e01f4317878507420214065c58d00be109400483990a0a110425480a905020a1419740c3877e20a2053c44f166501f606588290f5a1f342fd85df1fbe223402f809700fa0e1405383e707d2141404b800901fa05a40aa842105763ecc04c80c30c5e2a2c00f40fd801200ec2068fb3106220ec04c80c3155a2c0c65b841d19a500ee27c803b105e4c9c574403b80763242053c05f012e01f41c2800901520a048e68339014e0cdc27c8285002e199431f8a1d18ee3244577954f06c605fa065c24d10521eb4033804d035e1f342fd8fdf2afa22340048099019615fc1aa809720b20d3484240cb8196033430a89b304a2048a002c00507ed03ae002820e81d3001408540cd800a033205fc005017d0396002832481c7001452e40d9800a081a018c005006101d60028074804f001401340d7800a08a203fc00500fd034e00281b681a300140c740cb800a08aa041c0050105031e00280fe801b001400640c5800a4e82061c005143d02e60028a0e815f001405740b7800a118a05ac0050d8d02ce002874e8157001440c40a7800a073a050c0050bfd02760028bdc8137001415e4099800a510a04ac005146d024e002830c811f001490f408d800a0c5a045c005126902260028f70810f00140924081800a0ae203ec00525e901ee002899280f300144c6406b800a0afa034c00503a1019e00281ca80c30014195405d800a0fea025c00507e50126002831700160762021c49f060d00fe002803f0f863f8201fc03f1f160d2c85e403f86c24caa01cc4a30bba01ac3594037800a46a49d040358e4e0c4c3b6402b800a00ac9c2400b800a27a415c86cf0d261c24098838f0c7e002c3cb83bd0ef602aa005c0050d260e3c4f482b90d9e2454384863f034e002c69d87850052045c209840d03664d844b382751922021c599818f051e21a406f8073005605fc27b8149075a265c251844680570014123829305323aea00dc75f14b615da008c0050115003e6179523185100260058005800a205c002800f00220224016842507d6006c1d8802b165e324461787df006a00dc03e850500f603944608008806f026c0084035800a006c01580110112082401680cb074a00d2015c005001e006c1f58011005a1094015803588961412015c089000a0ec40158037006a032c1b883a5063e01f400492a5117d00de00283b102e6088201ac005187500ae002956a80370044227802c8013002410880cb07fe0dac1b4878503a900460028828801f0264002c02b0012004400d89f30092003c002879113e21ce402583bd0f7a02242d4859d01be044c4df813d006a015c0d8819703ba12c403b84af151a15c47fb40358012006c3c889f1001e012c0f38fb680570024008801b13e6012400780050d2e27c402580190196188c134826507aa09544da824307c248fc23d850d0782176c5d3819a802301a40048037043e003c3b4801100960064028814b005606b408382e90186136c4e2402b806e01440a5800f0ed21c8c38e800919921dc4044801107d600ac340856d12d208949188a15017100ae065808901be28ac09f85e5001208441ff80c100561e140ae88c50742025405b8160805700244a983b71d4600e422881088023003c516800f0ed2071c0df8009003200441db869b0d421f542f9802b00a228aa015c00f0ed21dc40e381bf0022006400483b70d361a843ea85c3006e30340e1843700f21dec315851f09a200ac2f987cf0f0a02243de870d0a661ce4065803f0086212c02e83af006a0ea40d280de80bb317c6488c7904821254387404381960d1409f814100861194572808d07722b9a021c00f0096456c77191550086445a01fc00f0ed2071c0df8011003200241db869b0d421f540e1843701121ce4028803e808713b494e86890d8a4a9a01fc04b0196037c09f8fa51fae39fc2938fdc8023022400787690e1a)))) (q (q (ReplayFast.packedGroup 6 0x10e00a84e08077184c0d6864d0a3a17740f48068805f0efc3e683130ed24e8c00980250dea006c00c802d2976009c346830f035a1e141d0876f0a661b6c014802f04de062c01d930101de494c494927305e61764125853100a6134409a803f818228ac0bc813c80774cb40d6864d0aee329c315803b1356078c179403b8c5a0b64939815301be26c4515402f86260bb41218060805b110c13680a5017100960d683130ede1da40058017005a1c2422180a0802f15c431f80b480270c4c1df802500261da43e6800b27460efc3b7868d005a06cc00b81430e1255e40fa86cf0c7a18ec13181e4802f15c401d4013877e0094189876927461f341dd876f003600a4187868d004e213c0178013002e087c0b7806104da040c228803f008e0c9c12c8039003615ac5b4806d00ae36ea017c3130ed21f341df8025004e55e433593a3109e1a3418783bb0ede006c0149549005e092c121823501d609b416b8103007e4c4400480390ad62da4252806d05f6062468f84b11b7500e60ff800904b600d2017c3bb0626006c00c802f10de0bb4253807908a100be1df83bb062600a400c8259005e183c34e815f011206142ee8063097e15ac04f402f80721a7430e802e80732644017c15f00d1009e18987690dea0c3c9d1876f003218f40da867b02e2010c25182370bb2174424d80e9264a009c12c811911fe259425e40278c7a00649b6886f132200bc40782ee804b0c4c3b493a30f9a1dbc00d80190c2a188430d86290ef61b2cabc867b0fde05c401c8043046e126c012802704b218ec1878576804b0c4c2888087017a03ec07a401b8f5a006c3e687d52b0a00940474035847a014420080b0805b045c004401b805a006c2fb85fb0be600a402f8009081a014403a95270069017e035802d003617dc2fd85f30052017c3868077081e002203bccd3196e2c0c67a868719c1017e016801b00520f8402f406b805a006c01492a30fd2017e0048051881e2962016d225003617dc2fd85f30052561431487e9005a00242068075007707fc04c402d805200242078401005a311a01ac1ff140900b617d840f080203f461f401b893a006c1338008803700ec00d802d1eea00d2016c03b003600b201dc5f30bee01d401d86fb0dea01443af802c80a300642e289b3020a086a01dc5f70abe17cc03a808b162210943b48019020200a42f985fb0bee172438682e1252200f4004800f85f60154204800f0075006e00c85f70b8a1eb402886fb1eea53543af86f50c46236410d862505c6006a016c5f3063200b201dc045081230bc07e8c28805b53bc2fb80290b8a177c2fd802d0076006406480090ede1c3401e840906462b7a01dc42500120bec2078401049200ec6238c4f0c5e289461f84ab00ea310453b86e70a8a2ca400f844d1805015661684091911013e58a80e3020500ee2078401188e04fc1244023a2fa38bc258917a803b20a400e88170012025c206849d0641007640b87ad00be10940118009003a00ec45e83b70f9a0e842fd85a5018a06b404b80a901ca0cbc577403b803a205c01d807d076d00ee09a801d102e008c03b83a1031a2234035804f122213e4579803b00aa325c6488aef18ca1d5c95e8845126212c472b404f902e007444687ad1fbe013a035c8170012025c06a80a8809f013c011805f12d2123c37f8095058a01aa03bc01d076d015602f8425004613e401d8c9719222bbc632855510964af4498888b10f612e403b80a301a201ec022c125186900ee02f8425004600243fc87f50b2a244c48e927710a200ec0ff88b90a7e212c5748b2f280e02b4617403b902e017c01180d1089a028c24185051096317c19f8ae8803b205c3d68023003a1bfc01d89b3247e18a404c805501ca205c4d9808f0c4a0b4c4a087ad247e0114325805f186a020c04285f716ea1b5424d818700720e2c98840859666324464b8135004618fc3c288170c96017c2128c6511be1554281884b171617cc0a68aef03fe237445c939702360e84168839104b9020e16989c3102d015640b803b0f5a48fc070403b801200ec05681228077015401d88171922002424e810680ab00ec40b8023003a1bfc169882f107601544e18b3280ab00ec41788170046106402a87351231015641d882f186a075c40b805f100e1c3421282d30a8613540518055024a04a202ac0230c7e0b4c2fd81fd0106030c05585d48077002401d8c9702461084011872d0832088201dc4211066002401180550076088202ac0090e5a0a0201dc4190501007601188170f5a017c00e89b30076015203dc0230166088441d817280ab00dc16f806b013610dc18a403b803a26cc01d869b06ea025201dc4cd017d00763f281ab011e168406740158032007400a930700f5008e4148e510076021429980550146029c01180ff08ea0242011c097102e20a43d682d300120364054840f081a1fa4132923f03661cbc06b878501e227bc01180ab0c5a18f44be80dd1f66017406582730de2042a078c785102e002405482650a0a06cc41487ad247e103c06c864b05a607f4085815901e2071420b87d31f6503c640b8009015209942828159036620a43d6923f081a036432582d30e8a27ec7d9862d1361035e40b956f1051029e04b881710520024053849d0151029e0428e5101fe5234a9c4085815a038402f84251ca2) (q (ReplayFast.packedGroup 5 0x1d7c6f180f9002a1f8c411815d0faa1dec3c9800f00161c2402484370009003e3af8729062600a47ba85c90db61c3400c80170316007c12e94c5005e12144ce805d0206114400482eb021e116c007803c805f48c404e80b50c5a030406f80f7145604f405b83a7059e0e6200fc21f05ca0b9c122823504660a6c4a1811f0049005e12b801385b60202006c3130ed2004c00680159902378c00c85fb0d0a2e040b087ab126626a49d9400d80260064189876908ee0edc6f18c81001a18f42f981b50fda18ec0b886cf0101003618987690ede004c00c83b71bc63204346801b0052005cabc897b02c227943d585c30b920054187801f0ad6009c037821f0019009e2998119133a04440348165004e09b40634027a826040c228802700110036189876f00261da46f18019076e1a3464089e502c2170c00a801f0ad60c3c2e495790ef625ec00b8533003600a4037825d142a062c11a800d1216040c228800905e20454013c45b00aa003c022401f861e0edc1898769003211dcabc877b12f6005c3b785330db6006c014801f043e062c2bb812b013e003450a802501de00ba012c10308a200e200ac0150e11007e12f865f0119005e6f185f702c1004e18987690ede0eec1df801f00261f2c00c85c526b6006c2e085c30b9217cc2fb8017134e009430a87830c260c3c2448027066e019c016890b25ca15da016c5330052040c228815f00120bec14f802301ee28ac05b93270089009e18987690ede0eec1df801f00261f2c00c85c526b6006c2e085c30be617dc00b89a7004a18543c186fb04da00b419a80eb009a090c0738066804b006418987690ede0eec1df801f002617149ad801b0b82170c2f985f7002e1bec37a830f004a06cc01683ad00d20f442b58042804b0c4c3b4801b0ede0eec1df801f002617042e185f30bee1f2c2e2935b002e1bd41878029004a15ac0698027020611440c580090582051c457402586261da43b783bb077e007c00985f70be6006c2e085c30f9617149ad8017061e00644d38577004a009a017c53109a2037c515813f007d009e18980eb0486087c17682ef019a07ac2284025831602d4918833704b21e0c16c87a2802f0c4c01280158c7e13dc37c8017002a01fc4e584b4804b00a400480c101be28ac09e8413081a04fc5128c90803f14cc00d8029003217342e987ab0f5e1f244de89a90012030406f80f701b6104c2068c910bd618c40d9801f145618f4086943c80270efc1dd83130ed2006c00c87cd27461e1400980250dea1a3401694bb004e00bc189876f061e1da437a803b035a1934315862d074200a406f8a2b073203da01dc6130076) (ReplayFast.packedGroup 4 0x1fac19d813a80071d7c07680290012103420980710e1a0c4c6488003090a08f4039802a8007037c0048413081a32442f580f7193e1e940ac8b3302761ddc0d188770c162b12000c313012a002c12883130ee20064006871d077e0eec394801b00023a9c0018cc9193a24540da87cd0bee10dc0038577006e05ec0d583370f05001e18987710116024c48582e1005a0472001c0010b3a002c12883130ee200341df83bb0e52006c0148791287a00244df8413081a05245778167027e21a42b8814e80030034391871d062600a434d822302ba1dec000806505be002407180da80030c4c04d83130062003411187930ef61c74391869b02ba002c12182510ee200641df83bb003600a439c826d05c209bc16f8003004a15cc2478000800706b4494400181e64cb4027800905f6008c18188b311622e4c423800f00060004003805900b602ec6e44003845a4f1432b920b1e3a000c902400f8066385a005c00d0e460c4c00c83b70016003c3f68017025e17ec00a401784ae0b6c6f94015801a1c8c00c83b70016003c3f683130e3a006c34d812f174624542e485f7086e026c18987710e5200a400c82db04ba00542b89231006d00560138576801f0edc189800f00ca066416d825c801f32a46f9400b80320034391871d076e1e14189801b0052))) (q (ReplayFast.packedGroup 3 0x1024617882b1865002e003801d003600a40048401081e00740058839259a3152005c401081e1ce481b400780020ef2002c6fb0ed1000e13380db0415000600e800100320034391801b00160eec1df875f0006269c0da8f75000e0104128824b062600a400787290e1a0c4c014801901020b8416f826f002206b449489ab000900460ff90550009003e004808105c209b409080210069001e189800700260962003c0031eea1d7c394870d0052254c264800581be03dc0608a2b027a04fc9938a2500ed000e3af871d0006001c34b879113e200143844007862600a412c800905ca0b9c16d8413081a036c057804b0022) (q (ReplayFast.packedGroup 1 0x7496680008007001c00e8727259a002422786511386000c002801c800353bc000801d0052002c0068c9b1666303c4b58c34801b002c00e80290012) (ReplayFast.packedGroup 0 0x741898003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36730 : (runProg 6 (evenMask 217) (s36730,get4 s36730 0) p36730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h84 h87 h90 h96 h112 h116 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3220 64),Z7287,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4586 u96 96),Z7791,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1520,(R Z5658 u112 112),Z1520,Z1520⟩,⟨(R u45 Z2301 45),(R Z6772 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3445,(R Z7381 u16 16),(R Z167 u20 20)⟩,⟨Z1097,(R (R Z4863 u96 96) u112 112),Z1097,Z1097⟩,⟨Z1769,(R Z5773 u96 96),Z1769,Z1769⟩,⟨(R u49 Z2524 49),(R Z6908 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z365,Z3654,Z7508,Z365⟩,⟨(R (R Z1223 u20 20) u23 23),(R Z5047 u112 112),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z1990,(R Z5862 u126 126),Z1990,Z1990⟩,⟨(R Z2781 u126 126),(R Z6990 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z591 u16 16),Z3880,Z7669,(R Z591 u16 16)⟩,⟨Z1383,(R Z5467 u96 96),Z1383,Z1383⟩,⟨Z2102,Z6336,Z2102,Z2102⟩,⟨(R u113 Z2937 113),Z7189,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3271 64),(R Z7308 u16 16),(R u65 Z26 65)⟩,⟨(R u84 Z922 84),(R Z4696 u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u78 Z1553 78),(R Z5703 u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2323 109),Z6808,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z194,Z3505,Z7417,Z194⟩,⟨Z1113,Z4885,Z1113,Z1113⟩,⟨(R u107 Z1828 107),Z5789,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R (R Z6926 u16 16) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z403 u70 70),Z3719,(R Z7573 u116 116),(R Z403 u70 70)⟩,⟨Z1258,Z5247,Z1258,Z1258⟩,⟨Z2029,Z6006,Z2029,Z2029⟩,⟨Z2819,(R Z7018 u70 70),Z2819,Z2819⟩⟩,⟨⟨Z616,(R Z4214 u96 96),Z7697,Z616⟩,⟨Z1413,(R (R Z5501 u112 112) u126 126),Z1413,Z1413⟩,⟨Z2201,Z6452,Z2201,Z2201⟩,⟨Z2999,Z7215,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,(R Z7333 u16 16),(R u1 Z43 1)⟩,⟨(R u84 Z1016 84),(R Z4746 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1611,(R Z5736 u126 126),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6836,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z271 u14 14),Z3566,Z7440,(R Z271 u14 14)⟩,⟨(R Z1147 u70 70),(R Z4956 u96 96),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1876,Z5815,Z1876,Z1876⟩,⟨Z2681,(R Z6944 u70 70),Z2681,Z2681⟩⟩,⟨⟨Z479,Z3771,Z7601,Z479⟩,⟨Z1308,(R Z5293 u112 112),Z1308,Z1308⟩,⟨Z2056,(R Z6094 u70 70),Z2056,Z2056⟩,⟨Z2844,Z7069,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4450 u90 90) u112 112),Z7728,(R u78 Z703 78)⟩,⟨(R (R Z1462 u90 90) u96 96),(R (R Z5608 u90 90) u96 96),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u107 Z2226 107),Z6646,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3063 64),Z7236,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R Z7354 u16 16),(R u65 Z117 65)⟩,⟨Z1042,(R Z4826 u90 90),Z1042,Z1042⟩,⟨(R u64 Z1638 64),(R Z5757 u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2506 113),Z6871,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z335,Z3609,Z7466,Z335⟩,⟨(R u87 Z1190 87),(R Z5007 u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1939,(R (R Z5845 u112 112) u126 126),Z1939,Z1939⟩,⟨Z2748,(R Z6969 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u107 Z547 107),Z3823,Z7643,(R u107 Z547 107)⟩,⟨Z1324,(R (R Z5438 u90 90) u112 112),Z1324,Z1324⟩,⟨Z2076,(R Z6244 u16 16),Z2076,Z2076⟩,⟨Z2870,Z7139,Z2870,Z2870⟩⟩,⟨⟨Z750,(R Z4548 u126 126),Z7763,Z750⟩,⟨Z1499,(R (R Z5630 u90 90) u126 126),Z1499,Z1499⟩,⟨(R u43 Z2243 43),Z6736,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3121 45),Z7257,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3255,(R Z7295 u16 16),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4616 u126 126),Z7806,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1526,(R (R Z5667 u96 96) u112 112),Z1526,Z1526⟩,⟨(R u45 Z2310 45),(R Z6777 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3464,(R (R Z7390 u16 16) u116 116),(R u84 Z175 84)⟩,⟨Z1101,(R Z4867 u96 96),Z1101,Z1101⟩,⟨Z1778,(R (R Z5777 u96 96) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R (R Z6912 u70 70) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3680,Z7531,(R Z375 u16 16)⟩,⟨(R Z1227 u20 20),(R Z5056 u126 126),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R Z1994 u70 70),(R (R Z5866 u112 112) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2785 u126 126),(R (R Z6996 u70 70) u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z599,(R Z3997 u90 90),Z7676,Z599⟩,⟨Z1391,(R (R Z5471 u96 96) u126 126),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6402,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2959,Z7193,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3275 64),(R Z7320 u16 16),(R u65 Z30 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z4704 u112 112) u126 126),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1575,(R Z5709 u96 96),Z1575,Z1575⟩,⟨(R u109 Z2327 109),Z6818,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3521,Z7423,(R u65 Z231 65)⟩,⟨Z1125,(R Z4894 u112 112),Z1125,Z1125⟩,⟨Z1841,(R Z5794 u126 126),Z1841,Z1841⟩,⟨(R u49 Z2588 49),(R (R Z6930 u16 16) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,Z7581,(R u65 Z434 65)⟩,⟨Z1276,(R Z5266 u126 126),Z1276,Z1276⟩,⟨Z2043,(R Z6042 u70 70),Z2043,Z2043⟩,⟨(R u87 Z2823 87),(R (R Z7029 u70 70) u116 116),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4246 u126 126),Z7706,(R u45 Z634 45)⟩,⟨Z1419,(R Z5506 u126 126),Z1419,Z1419⟩,⟨Z2205,Z6468,Z2205,Z2205⟩,⟨Z3021,Z7221,Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3324,(R Z7337 u16 16),(R u65 Z64 65)⟩,⟨(R u84 Z1021 84),Z4750,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u87 Z1615 87),Z5742,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6844,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z309,Z3574,Z7447,Z309⟩,⟨(R u87 Z1178 87),(R (R Z4981 u90 90) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1886 u116 116),(R Z5823 u112 112),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R u113 Z2708 113),(R Z6950 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3794,Z7619,(R u78 Z492 78)⟩,⟨Z1312,(R Z5301 u126 126),Z1312,Z1312⟩,⟨Z2060,Z6136,Z2060,Z2060⟩,⟨(R u64 Z2849 64),Z7087,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4468 u90 90),Z7737,(R u78 Z716 78)⟩,⟨Z1471,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1471,Z1471⟩,⟨(R u107 Z2230 107),(R Z6713 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3082,Z7241,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3388,(R Z7360 u16 16),(R u65 Z127 65)⟩,⟨Z1067,(R Z4834 u90 90),Z1067,Z1067⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5761 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6886 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3616,Z7476,(R u87 Z342 87)⟩,⟨(R u87 Z1194 87),(R (R Z5016 u96 96) u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1956,Z5849,Z1956,Z1956⟩,⟨Z2754,(R Z6974 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z556 107),Z3843,Z7649,(R u107 Z556 107)⟩,⟨Z1328,(R Z5442 u90 90),Z1328,Z1328⟩,⟨Z2082,(R Z6272 u16 16),Z2082,Z2082⟩,⟨(R (R Z2888 u116 116) u128 128),(R Z7175 u16 16),(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z756,(R Z4566 u96 96),(R Z7771 u116 116),Z756⟩,⟨Z1504,(R Z5639 u90 90),Z1504,Z1504⟩,⟨(R u43 Z2248 43),Z6751,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3147 109),Z7261,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3262 u128 128),(R Z7299 u16 16),(R u1 Z18 1)⟩,⟨Z883,(R Z4656 u112 112),(R Z7823 u116 116),Z883⟩,⟨Z1534,(R Z5671 u96 96),Z1534,Z1534⟩,⟨(R u109 Z2314 109),Z6791,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3491,Z7405,(R u84 Z179 84)⟩,⟨Z1105,Z4872,Z1105,Z1105⟩,⟨Z1782,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R (R Z6918 u16 16) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z386,Z3694,Z7548,Z386⟩,⟨(R u87 (R u84 Z1233 84) 87),Z5219,(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z2006,Z5870,Z2006,Z2006⟩,⟨Z2793,(R Z7002 u70 70),Z2793,Z2793⟩⟩,⟨⟨Z606,(R Z4044 u126 126),Z7682,Z606⟩,⟨Z1403,(R Z5483 u112 112),Z1403,Z1403⟩,⟨Z2176,Z6414,Z2176,Z2176⟩,⟨Z2972,(R Z7197 u116 116),Z2972,Z2972⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3279 64),(R Z7324 u16 16),Z35⟩,⟨(R Z962 u23 23),(R Z4714 u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1582,(R Z5713 u96 96),Z1582,Z1582⟩,⟨(R u45 Z2331 45),Z6823,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3546,Z7428,(R u65 Z239 65)⟩,⟨Z1132,Z4898,Z1132,Z1132⟩,⟨Z1853,Z5801,Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z6935 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3760,Z7588,(R u65 Z449 65)⟩,⟨Z1292,(R Z5273 u96 96),Z1292,Z1292⟩,⟨Z2048,(R Z6054 u70 70),Z2048,Z2048⟩,⟨(R u87 Z2831 87),Z7042,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4330 u96 96),(R Z7713 u116 116),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1426,(R Z5590 u90 90),Z1426,Z1426⟩,⟨(R u43 Z2213 43),Z6510,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3035 107),Z7227,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,(R Z7341 u16 16),(R u65 Z71 65)⟩,⟨(R u84 Z1029 84),Z4776,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1621 u96 96),(R Z5746 u112 112),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2490 49),Z6852,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3589,Z7453,(R Z323 u23 23)⟩,⟨(R u87 Z1182 87),(R Z4987 u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1890,(R Z5829 u112 112),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z6959 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3810,Z7634,(R Z509 u90 90)⟩,⟨Z1316,(R Z5308 u126 126),Z1316,Z1316⟩,⟨Z2064,Z6188,Z2064,Z2064⟩,⟨Z2853,(R Z7123 u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z4506 u126 126),Z7748,(R u78 (R Z721 u70 70) 78)⟩,⟨Z1489,(R (R Z5616 u90 90) u96 96),Z1489,Z1489⟩,⟨(R u107 Z2235 107),(R Z6719 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3101 u128 128),Z7246,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3413,(R (R Z7365 u16 16) u116 116),Z141⟩,⟨(R u87 Z1072 87),(R Z4844 u112 112),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1731,(R Z5765 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R Z6895 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z348,Z3632,Z7484,Z348⟩,⟨(R u87 Z1198 87),(R Z5020 u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1965,(R Z5853 u112 112),Z1965,Z1965⟩,⟨Z2760,(R Z6978 u70 70),Z2760,Z2760⟩⟩,⟨⟨Z565,Z3855,Z7654,Z565⟩,⟨Z1360,(R Z5452 u126 126),Z1360,Z1360⟩,⟨Z2091,Z6302,Z2091,Z2091⟩,⟨(R (R Z2892 u116 116) u128 128),(R Z7179 u16 16),(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z773,(R Z4574 u96 96),Z7778,Z773⟩,⟨Z1510,(R (R Z5644 u90 90) u112 112),Z1510,Z1510⟩,⟨(R u107 Z2270 107),Z6760,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3162 64),Z7270,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3267 64),(R Z7303 u16 16),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R Z4676 u112 112),Z7837,(R Z906 u20 20)⟩,⟨(R Z1542 u14 14),(R Z5698 u112 112),(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨(R u109 Z2319 109),Z6800,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z185,Z3498,Z7413,Z185⟩,⟨Z1109,(R Z4878 u112 112),Z1109,Z1109⟩,⟨(R u107 Z1815 107),(R Z5785 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R (R Z6922 u16 16) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z397,Z3712,Z7568,Z397⟩,⟨(R u84 Z1240 84),(R Z5241 u90 90),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2021,Z5964,Z2021,Z2021⟩,⟨Z2815,(R Z7006 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z612,(R Z4104 u112 112),Z7691,Z612⟩,⟨Z1409,(R Z5494 u112 112),Z1409,Z1409⟩,⟨Z2196,(R Z6430 u116 116),Z2196,Z2196⟩,⟨(R (R Z2995 u90 90) u126 126),Z7206,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3283 64),(R Z7328 u16 16),(R u1 Z39 1)⟩,⟨(R u84 Z970 84),Z4728,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1591,(R Z5723 u126 126),Z1591,Z1591⟩,⟨(R u45 Z2337 45),Z6832,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z263,Z3555,Z7434,Z263⟩,⟨(R Z1142 u70 70),(R Z4903 u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1863,(R Z5810 u112 112),Z1863,Z1863⟩,⟨(R Z2651 u20 20),(R Z6939 u70 70),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z463,Z3764,Z7595,Z463⟩,⟨(R Z1302 u90 90),Z5281,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2052,(R Z6066 u70 70),Z2052,Z2052⟩,⟨Z2840,(R Z7055 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u109 Z660 109),Z4338,Z7721,(R u109 Z660 109)⟩,⟨(R u84 Z1447 84),(R (R Z5598 u90 90) u96 96),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2222 43),(R Z6584 u116 116),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),Z7232,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,(R Z7347 u16 16),(R u1 Z91 1)⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z4800 u90 90),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1630,(R Z5752 u126 126),Z1630,Z1630⟩,⟨(R u49 Z2496 49),Z6859,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z331,Z3598,Z7457,Z331⟩,⟨(R u87 Z1186 87),(R Z4997 u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1924 109),(R Z5835 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),(R Z6964 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3817,(R Z7638 u116 116),(R u43 Z522 43)⟩,⟨Z1320,(R Z5432 u90 90),Z1320,Z1320⟩,⟨Z2068,Z6218,Z2068,Z2068⟩,⟨(R u64 Z2858 64),Z7131,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4534 u112 112),Z7756,(R Z746 u16 16)⟩,⟨Z1495,(R Z5626 u90 90),Z1495,Z1495⟩,⟨(R u107 Z2239 107),(R Z6723 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,Z7251,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3433,(R Z7374 u16 16),(R Z162 u20 20)⟩,⟨(R u87 Z1084 87),(R Z4859 u96 96),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1754,(R (R Z5769 u96 96) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2520 113),(R Z6904 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z357,Z3639,Z7497,Z357⟩,⟨Z1216,(R Z5031 u112 112),Z1216,Z1216⟩,⟨Z1975,Z5857,Z1975,Z1975⟩,⟨Z2772,(R Z6985 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R Z587 u16 16),Z3874,Z7658,(R Z587 u16 16)⟩,⟨Z1367,(R Z5462 u126 126),Z1367,Z1367⟩,⟨Z2098,Z6320,Z2098,Z2098⟩,⟨(R u113 Z2921 113),(R (R Z7183 u16 16) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4581 u96 96) u126 126),Z7783,(R u78 Z804 78)⟩,⟨Z1516,(R (R Z5648 u90 90) u126 126),Z1516,Z1516⟩,⟨(R u107 Z2277 107),(R Z6768 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3174 64),Z7279,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3237,Z7288,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4588 u96 96),Z7792,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1521,(R Z5661 u126 126),Z1521,Z1521⟩,⟨(R u45 Z2306 45),(R Z6773 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z172,Z3460,(R Z7384 u16 16),Z172⟩,⟨Z1098,(R Z4864 u96 96),Z1098,Z1098⟩,⟨Z1772,(R (R Z5774 u96 96) u112 112),Z1772,Z1772⟩,⟨(R u49 Z2525 49),(R Z6909 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z366,Z3671,Z7518,Z366⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R Z5049 u112 112) u126 126),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R Z1991 u70 70),(R Z5863 u112 112),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2782 u126 126),(R Z6992 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z592,Z3881,(R Z7673 u116 116),Z592⟩,⟨Z1385,(R (R Z5468 u96 96) u112 112),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6350,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2942,Z7190,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3272 64),(R Z7311 u16 16),(R u65 Z27 65)⟩,⟨(R u84 Z925 84),(R Z4698 u112 112),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z5705 u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2324 109),Z6809,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,(R Z7418 u116 116),(R u1 Z195 1)⟩,⟨Z1114,(R Z4887 u126 126),Z1114,Z1114⟩,⟨(R u107 Z1830 107),(R Z5791 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2577 49),(R (R (R Z6927 u16 16) u70 70) u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z405 u70 70),Z3721,Z7574,(R Z405 u70 70)⟩,⟨Z1261,(R Z5248 u96 96),Z1261,Z1261⟩,⟨Z2032,Z6008,Z2032,Z2032⟩,⟨(R u87 Z2820 87),(R (R Z7022 u70 70) u116 116),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z617,(R Z4216 u96 96),(R Z7700 u116 116),Z617⟩,⟨Z1414,(R Z5502 u112 112),Z1414,Z1414⟩,⟨Z2202,Z6458,Z2202,Z2202⟩,⟨(R u43 Z3009 43),Z7216,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,(R Z7334 u16 16),(R u1 Z44 1)⟩,⟨(R u84 Z1017 84),Z4747,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u87 Z1612 87),Z5737,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6837,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3569,Z7442,(R Z272 u14 14)⟩,⟨(R u87 Z1175 87),(R Z4961 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1878,(R Z5816 u126 126),Z1878,Z1878⟩,⟨(R u49 Z2682 49),(R Z6946 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3773,Z7602,(R Z480 u14 14)⟩,⟨Z1309,Z5294,Z1309,Z1309⟩,⟨Z2057,(R Z6108 u16 16),Z2057,Z2057⟩,⟨(R u64 Z2845 64),Z7073,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4452 u90 90) u112 112),Z7734,(R u78 Z709 78)⟩,⟨Z1466,(R (R Z5609 u90 90) u96 96),Z1466,Z1466⟩,⟨(R u107 Z2227 107),(R Z6656 u116 116),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3065 64),Z7238,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3378,(R Z7355 u16 16),(R u65 Z118 65)⟩,⟨(R Z1063 u23 23),(R Z4827 u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u64 Z1640 64),(R Z5758 u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2507 113),Z6872,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3613,Z7468,(R u87 Z336 87)⟩,⟨(R u87 Z1191 87),(R Z5010 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1943,(R Z5846 u112 112),Z1943,Z1943⟩,⟨Z2749,(R Z6971 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R u107 Z548 107),Z3825,Z7645,(R u107 Z548 107)⟩,⟨Z1325,(R Z5439 u90 90),Z1325,Z1325⟩,⟨Z2078,(R Z6262 u16 16),Z2078,Z2078⟩,⟨Z2876,(R Z7140 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z752,(R Z4556 u96 96),Z7764,Z752⟩,⟨Z1500,(R (R Z5633 u90 90) u112 112),Z1500,Z1500⟩,⟨(R u43 Z2244 43),Z6739,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3125 45),Z7258,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3258 u128 128),(R Z7296 u16 16),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4632 u112 112),(R Z7808 u116 116),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1528,(R Z5668 u96 96),Z1528,Z1528⟩,⟨(R u45 Z2311 45),Z6782,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z176,Z3465,(R Z7393 u16 16),Z176⟩,⟨Z1102,Z4868,Z1102,Z1102⟩,⟨Z1779,(R Z5778 u96 96),Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R Z6913 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3682,Z7532,(R Z378 u16 16)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z5209 u90 90),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R Z1995 u70 70),(R Z5867 u112 112),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2786 u126 126),(R Z6997 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z602,(R Z4010 u96 96),(R Z7678 u116 116),Z602⟩,⟨Z1392,(R Z5472 u96 96),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6404,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2962,Z7194,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3276 64),(R Z7321 u16 16),(R u65 Z31 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z4706 u112 112),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1576,(R Z5710 u96 96),Z1576,Z1576⟩,⟨(R u109 Z2328 109),Z6819,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3522,Z7424,(R u65 Z232 65)⟩,⟨Z1126,(R Z4895 u112 112),Z1126,Z1126⟩,⟨Z1844,(R Z5797 u112 112),Z1844,Z1844⟩,⟨(R u113 Z2613 113),(R Z6932 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3756,(R Z7583 u116 116),(R u65 Z437 65)⟩,⟨Z1278,Z5267,Z1278,Z1278⟩,⟨Z2044,(R Z6044 u70 70),Z2044,Z2044⟩,⟨Z2827,(R Z7032 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R Z639 u14 14),(R Z4248 u126 126),Z7708,(R Z639 u14 14)⟩,⟨Z1420,Z5507,Z1420,Z1420⟩,⟨Z2206,Z6480,Z2206,Z2206⟩,⟨(R u107 Z3028 107),(R Z7222 u116 116),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R (R Z7338 u16 16) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z1023 84),Z4772,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u87 Z1616 87),(R Z5743 u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6848,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z315,Z3575,(R Z7448 u116 116),Z315⟩,⟨(R u87 Z1179 87),(R Z4982 u90 90),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1887 u116 116),Z5825,(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u113 Z2712 113),(R Z6951 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3795,(R Z7623 u116 116),(R u78 Z496 78)⟩,⟨Z1313,(R Z5303 u112 112),Z1313,Z1313⟩,⟨Z2061,Z6144,Z2061,Z2061⟩,⟨Z2850,Z7097,Z2850,Z2850⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R Z4474 u96 96),Z7738,(R u78 (R Z718 u70 70) 78)⟩,⟨Z1477,(R (R Z5613 u90 90) u96 96),Z1477,Z1477⟩,⟨(R u107 Z2232 107),(R Z6714 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3094,Z7242,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3395,(R Z7362 u16 16),(R u65 Z128 65)⟩,⟨(R Z1068 u23 23),(R Z4835 u90 90),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5762 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6890 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3617,Z7477,(R u87 Z343 87)⟩,⟨(R u87 Z1195 87),(R Z5017 u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1959,(R Z5850 u126 126),Z1959,Z1959⟩,⟨Z2756,(R Z6975 u70 70),Z2756,Z2756⟩⟩,⟨⟨(R u107 Z557 107),Z3845,Z7650,(R u107 Z557 107)⟩,⟨Z1329,(R Z5444 u96 96),Z1329,Z1329⟩,⟨Z2085,Z6296,Z2085,Z2085⟩,⟨(R Z2889 u116 116),(R Z7176 u16 16),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z758,(R Z4568 u96 96),Z7772,Z758⟩,⟨Z1506,(R Z5640 u90 90),Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z6752,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3150 109),Z7263,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R Z7300 u16 16),(R u65 Z19 65)⟩,⟨Z901,(R Z4666 u126 126),(R Z7833 u116 116),Z901⟩,⟨Z1537,Z5692,Z1537,Z1537⟩,⟨(R u109 Z2315 109),Z6794,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3493,Z7409,(R u84 Z181 84)⟩,⟨Z1106,Z4873,Z1106,Z1106⟩,⟨Z1784,(R (R Z5782 u96 96) u112 112),Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R (R Z6919 u16 16) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z387,Z3707,Z7555,Z387⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z5220 u126 126),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2017,(R Z5871 u126 126),Z2017,Z2017⟩,⟨Z2795,(R Z7003 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z607,(R Z4082 u96 96),Z7683,Z607⟩,⟨Z1404,Z5484,Z1404,Z1404⟩,⟨Z2177,Z6418,Z2177,Z2177⟩,⟨Z2975,Z7198,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3280 64),(R Z7325 u16 16),(R u1 Z36 1)⟩,⟨(R u87 (R u84 Z967 84) 87),(R Z4716 u126 126),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1584,(R Z5714 u96 96),Z1584,Z1584⟩,⟨(R u45 Z2332 45),(R Z6824 u116 116),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z244 u70 70),Z3547,(R Z7429 u116 116),(R Z244 u70 70)⟩,⟨Z1134,(R Z4899 u126 126),Z1134,Z1134⟩,⟨Z1856,(R Z5807 u112 112),Z1856,Z1856⟩,⟨(R Z2626 u116 116),(R Z6936 u70 70),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z455,Z3761,Z7590,Z455⟩,⟨Z1293,(R (R Z5275 u96 96) u126 126),Z1293,Z1293⟩,⟨Z2049,(R Z6056 u70 70),Z2049,Z2049⟩,⟨(R u87 Z2832 87),Z7043,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4331 u96 96),Z7714,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1429,(R (R Z5593 u90 90) u112 112),Z1429,Z1429⟩,⟨(R u43 Z2214 43),Z6518,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),Z7228,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3351,(R Z7343 u16 16),(R Z87 u70 70)⟩,⟨(R u84 Z1032 84),(R Z4779 u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1626,(R Z5748 u126 126),Z1626,Z1626⟩,⟨(R u49 Z2491 49),Z6853,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z328,Z3591,Z7454,Z328⟩,⟨(R u87 Z1183 87),(R Z4988 u90 90),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z1892 45),(R (R Z5830 u112 112) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R Z6960 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z3811,Z7635,Z512⟩,⟨Z1317,Z5309,Z1317,Z1317⟩,⟨Z2065,Z6206,Z2065,Z2065⟩,⟨(R u64 Z2855 64),Z7124,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4512,Z7750,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1490,(R (R Z5620 u90 90) u112 112),Z1490,Z1490⟩,⟨(R u107 Z2236 107),(R Z6720 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3102 u116 116),Z7248,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩⟩,⟨⟨⟨Z146,Z3415,(R Z7366 u16 16),Z146⟩,⟨Z1076,(R Z4849 u96 96),Z1076,Z1076⟩,⟨Z1742,(R (R Z5766 u96 96) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2516 113),(R (R Z6901 u16 16) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z353,Z3633,Z7489,Z353⟩,⟨(R u87 Z1199 87),(R Z5024 u112 112),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1967,(R Z5854 u112 112),Z1967,Z1967⟩,⟨Z2763,(R Z6980 u70 70),Z2763,Z2763⟩⟩,⟨⟨Z567,Z3861,(R Z7655 u116 116),Z567⟩,⟨Z1361,(R Z5454 u96 96),Z1361,Z1361⟩,⟨Z2094,Z6304,Z2094,Z2094⟩,⟨Z2893,(R Z7180 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z774,(R Z4576 u96 96),Z7779,Z774⟩,⟨Z1513,(R (R (R Z5645 u90 90) u112 112) u126 126),Z1513,Z1513⟩,⟨(R u107 Z2271 107),(R Z6764 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3169 64),Z7272,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3268 64),(R Z7304 u16 16),(R u65 Z23 65)⟩,⟨(R Z907 u20 20),(R Z4688 u126 126),(R Z7843 u116 116),(R Z907 u20 20)⟩,⟨(R Z1543 u14 14),(R Z5699 u112 112),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 Z2320 109),Z6802,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3500,Z7414,(R u84 Z186 84)⟩,⟨Z1110,Z4879,Z1110,Z1110⟩,⟨(R u107 Z1818 107),(R (R Z5786 u96 96) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R (R Z6923 u16 16) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z399,Z3713,Z7569,Z399⟩,⟨Z1243,(R (R Z5242 u90 90) u112 112),Z1243,Z1243⟩,⟨Z2022,Z5978,Z2022,Z2022⟩,⟨Z2816,(R Z7007 u70 70),Z2816,Z2816⟩⟩,⟨⟨Z613,(R Z4114 u126 126),Z7693,Z613⟩,⟨Z1410,(R Z5497 u126 126),Z1410,Z1410⟩,⟨Z2197,Z6434,Z2197,Z2197⟩,⟨(R Z2996 u90 90),Z7209,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3284 64),(R Z7329 u16 16),(R u1 Z40 1)⟩,⟨(R u84 Z972 84),(R Z4730 u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1594 u23 23),Z5724,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2360 109),Z6833,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3557,Z7435,(R Z268 u14 14)⟩,⟨(R Z1144 u70 70),(R Z4927 u96 96),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1864,(R Z5812 u126 126),Z1864,Z1864⟩,⟨(R Z2652 u20 20),(R Z6940 u70 70),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z469,Z3765,Z7598,Z469⟩,⟨(R Z1304 u90 90),(R Z5287 u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2053,(R Z6068 u70 70),Z2053,Z2053⟩,⟨Z2841,(R Z7056 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u109 Z663 109),(R Z4422 u90 90),(R Z7723 u116 116),(R u109 Z663 109)⟩,⟨(R u84 Z1448 84),(R (R Z5603 u90 90) u112 112),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2223 43),Z6604,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),(R Z7233 u116 116),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,(R Z7349 u16 16),(R u1 Z100 1)⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z4803 u96 96),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u64 Z1632 64),(R Z5753 u96 96),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2499 49),Z6863,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3599,Z7459,(R u87 Z332 87)⟩,⟨(R u87 Z1187 87),Z4999,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1925 109),(R Z5837 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,(R Z6965 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z531 43),Z3818,Z7639,(R u43 Z531 43)⟩,⟨Z1321,(R (R Z5433 u90 90) u96 96),Z1321,Z1321⟩,⟨Z2069,(R Z6234 u16 16),Z2069,Z2069⟩,⟨Z2859,Z7133,Z2859,Z2859⟩⟩,⟨⟨(R Z747 u16 16),(R Z4536 u112 112),Z7757,(R Z747 u16 16)⟩,⟨Z1496,(R (R Z5627 u90 90) u112 112),Z1496,Z1496⟩,⟨(R u107 Z2240 107),(R Z6725 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),(R Z7252 u116 116),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3434,(R Z7377 u16 16),(R Z164 u20 20)⟩,⟨Z1093,(R Z4860 u96 96),Z1093,Z1093⟩,⟨Z1755,(R Z5770 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z6905 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z359,Z3641,Z7503,Z359⟩,⟨Z1217,Z5033,Z1217,Z1217⟩,⟨Z1981,(R Z5858 u126 126),Z1981,Z1981⟩,⟨Z2773,(R Z6986 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R Z588 u16 16),Z3875,Z7660,(R Z588 u16 16)⟩,⟨Z1371,(R Z5464 u96 96),Z1371,Z1371⟩,⟨(R Z2099 u112 112),Z6326,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u113 Z2924 113),(R Z7184 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z805 78),(R (R Z4582 u96 96) u126 126),(R Z7787 u116 116),(R u78 Z805 78)⟩,⟨Z1517,(R (R Z5650 u90 90) u126 126),Z1517,Z1517⟩,⟨(R u107 Z2278 107),(R Z6769 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3176,Z7281,Z3176,Z3176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3248,(R Z7293 u16 16),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4604 u112 112),(R Z7798 u116 116),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1523,Z5662,Z1523,Z1523⟩,⟨(R u45 Z2308 45),(R (R Z6774 u16 16) u116 116),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3462,(R Z7386 u16 16),(R u84 Z173 84)⟩,⟨Z1099,(R Z4865 u96 96),Z1099,Z1099⟩,⟨Z1774,(R Z5775 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2526 49),(R Z6910 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z369,Z3672,Z7520,Z369⟩,⟨(R Z1225 u23 23),(R Z5050 u112 112),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R Z1992 u70 70),(R (R Z5864 u112 112) u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2783,(R Z6994 u70 70),Z2783,Z2783⟩⟩,⟨⟨Z593,Z3883,Z7674,Z593⟩,⟨Z1387,(R Z5469 u96 96),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6368,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,Z7191,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3273 64),(R Z7316 u16 16),(R u65 Z28 65)⟩,⟨(R Z934 u90 90),(R Z4700 u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1572,(R Z5707 u126 126),Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z6812,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3517,Z7419,(R u1 Z200 1)⟩,⟨Z1115,(R Z4889 u112 112),Z1115,Z1115⟩,⟨Z1833,Z5792,Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R (R Z6928 u16 16) u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z406,Z3722,Z7576,Z406⟩,⟨Z1266,Z5257,Z1266,Z1266⟩,⟨Z2038,(R Z6034 u70 70),Z2038,Z2038⟩,⟨Z2821,(R Z7025 u70 70),Z2821,Z2821⟩⟩,⟨⟨Z618,(R Z4234 u112 112),Z7701,Z618⟩,⟨Z1416,Z5503,Z1416,Z1416⟩,⟨Z2203,Z6460,Z2203,Z2203⟩,⟨(R u43 Z3018 43),Z7217,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,(R Z7335 u16 16),(R u1 Z45 1)⟩,⟨(R u84 Z1018 84),Z4748,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u87 Z1613 87),(R Z5738 u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6839,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3570,Z7444,(R Z273 u14 14)⟩,⟨(R u87 Z1176 87),(R Z4964 u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1884 u116 116),(R Z5818 u112 112),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u49 Z2688 49),(R Z6947 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z484 u14 14),Z3774,Z7603,(R Z484 u14 14)⟩,⟨Z1310,(R Z5296 u126 126),Z1310,Z1310⟩,⟨Z2058,Z6112,Z2058,Z2058⟩,⟨Z2846,Z7076,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z710 78),(R Z4455 u90 90),Z7735,(R u78 Z710 78)⟩,⟨Z1467,(R (R Z5610 u90 90) u96 96),Z1467,Z1467⟩,⟨(R u107 Z2228 107),Z6666,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3067,Z7239,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3380,(R Z7356 u16 16),(R u65 Z125 65)⟩,⟨(R Z1064 u23 23),(R (R Z4828 u90 90) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u64 Z1643 64),(R (R Z5759 u96 96) u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2508 113),(R Z6884 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3614,(R Z7474 u116 116),(R u87 Z340 87)⟩,⟨(R u87 Z1192 87),(R Z5012 u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1946,Z5847,Z1946,Z1946⟩,⟨Z2750,(R Z6972 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u107 Z551 107),Z3830,(R Z7647 u116 116),(R u107 Z551 107)⟩,⟨Z1326,(R Z5440 u90 90),Z1326,Z1326⟩,⟨Z2079,(R Z6264 u16 16),Z2079,Z2079⟩,⟨Z2882,Z7142,Z2882,Z2882⟩⟩,⟨⟨Z753,(R Z4560 u96 96),Z7769,Z753⟩,⟨Z1501,(R (R Z5636 u90 90) u126 126),Z1501,Z1501⟩,⟨(R u43 Z2246 43),Z6742,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3143 109),Z7259,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3260 u128 128),(R Z7297 u16 16),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4642 u126 126),(R Z7818 u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1530,(R Z5669 u96 96),Z1530,Z1530⟩,⟨(R u45 Z2312 45),Z6784,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3488,Z7400,(R u84 Z177 84)⟩,⟨Z1103,Z4869,Z1103,Z1103⟩,⟨Z1780,(R (R Z5779 u96 96) u112 112),Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R Z6915 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3683,(R Z7534 u116 116),(R Z379 u16 16)⟩,⟨(R u87 Z1230 87),(R Z5212 u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1996,(R (R Z5868 u112 112) u126 126),Z1996,Z1996⟩,⟨Z2787,(R Z6999 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z603,(R Z4012 u96 96),(R Z7679 u116 116),Z603⟩,⟨Z1393,Z5473,Z1393,Z1393⟩,⟨Z2155,Z6406,Z2155,Z2155⟩,⟨Z2965,Z7195,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3277 64),(R Z7322 u16 16),(R u65 Z32 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z4708 u112 112),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1578,(R Z5711 u96 96),Z1578,Z1578⟩,⟨Z2329,Z6820,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z233 65),Z3525,Z7425,(R u65 Z233 65)⟩,⟨Z1128,(R (R Z4896 u112 112) u126 126),Z1128,Z1128⟩,⟨Z1849,Z5798,Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z6933 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,Z7584,(R u65 Z440 65)⟩,⟨Z1279,(R Z5270 u96 96),Z1279,Z1279⟩,⟨Z2046,(R Z6050 u70 70),Z2046,Z2046⟩,⟨(R u87 Z2828 87),Z7038,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4252,Z7710,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1423,(R Z5508 u126 126),Z1423,Z1423⟩,⟨(R u43 Z2210 43),Z6486,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3031 107),Z7223,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3327,(R Z7339 u16 16),(R u65 Z69 65)⟩,⟨(R u84 Z1026 84),(R Z4774 u96 96),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1617,(R Z5744 u112 112),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6849,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z318,Z3578,Z7449,Z318⟩,⟨(R u87 Z1180 87),(R Z4983 u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1888 u116 116),(R Z5826 u126 126),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u113 Z2713 113),(R Z6953 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3799,Z7628,(R u78 Z498 78)⟩,⟨Z1314,(R (R Z5305 u112 112) u126 126),Z1314,Z1314⟩,⟨Z2062,Z6182,Z2062,Z2062⟩,⟨(R u64 Z2851 64),Z7109,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4476 u96 96),Z7739,(R u78 (R Z719 u70 70) 78)⟩,⟨Z1487,(R (R Z5614 u90 90) u96 96),Z1487,Z1487⟩,⟨(R u107 Z2233 107),(R (R Z6715 u16 16) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z7243 u116 116),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3399,(R Z7363 u16 16),(R u65 Z130 65)⟩,⟨(R u87 Z1070 87),(R (R Z4836 u90 90) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5763 u96 96) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6891 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3618,(R Z7481 u116 116),(R u87 Z345 87)⟩,⟨(R u87 Z1196 87),(R Z5018 u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1962,Z5851,Z1962,Z1962⟩,⟨Z2757,(R Z6976 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z558 107),Z3847,Z7652,(R u107 Z558 107)⟩,⟨Z1330,(R Z5449 u112 112),Z1330,Z1330⟩,⟨Z2087,Z6298,Z2087,Z2087⟩,⟨(R Z2890 u128 128),(R Z7177 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z767,(R (R Z4570 u96 96) u112 112),Z7776,Z767⟩,⟨Z1507,(R (R Z5641 u90 90) u126 126),Z1507,Z1507⟩,⟨(R u43 Z2251 43),Z6755,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3151 109),Z7266,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3265 64),(R Z7301 u16 16),(R u65 Z20 65)⟩,⟨(R Z904 u20 20),(R Z4668 u126 126),(R Z7834 u116 116),(R Z904 u20 20)⟩,⟨(R Z1540 u14 14),(R Z5693 u112 112),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2316 109),Z6797,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3495,Z7411,(R u84 Z183 84)⟩,⟨Z1107,(R Z4874 u126 126),Z1107,Z1107⟩,⟨(R u43 Z1789 43),(R Z5783 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R (R Z6920 u16 16) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z388,Z3708,(R Z7557 u116 116),Z388⟩,⟨(R u87 Z1237 87),(R Z5235 u90 90),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2018,(R Z5872 u126 126),Z2018,Z2018⟩,⟨(R Z2809 u23 23),(R (R Z7004 u70 70) u116 116),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z608,(R Z4084 u96 96),Z7688,Z608⟩,⟨Z1407,Z5485,Z1407,Z1407⟩,⟨Z2178,Z6422,Z2178,Z2178⟩,⟨Z2986,Z7200,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3281 64),(R Z7326 u16 16),(R u1 Z37 1)⟩,⟨(R u87 (R u84 Z968 84) 87),(R Z4722 u126 126),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1585,(R (R Z5715 u96 96) u126 126),Z1585,Z1585⟩,⟨(R u45 Z2334 45),Z6825,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z251,Z3550,Z7430,Z251⟩,⟨Z1136,Z4900,Z1136,Z1136⟩,⟨Z1859,(R Z5808 u112 112),Z1859,Z1859⟩,⟨Z2649,(R Z6937 u70 70),Z2649,Z2649⟩⟩,⟨⟨Z459,Z3762,(R Z7592 u116 116),Z459⟩,⟨Z1299,(R Z5276 u96 96),Z1299,Z1299⟩,⟨Z2050,(R Z6058 u70 70),Z2050,Z2050⟩,⟨(R u87 Z2833 87),Z7049,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4332 u96 96),(R Z7718 u116 116),(R u109 Z657 109)⟩,⟨Z1432,(R Z5595 u90 90),Z1432,Z1432⟩,⟨(R u43 Z2216 43),Z6520,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3041 107),Z7229,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z88,Z3352,(R Z7344 u16 16),Z88⟩,⟨(R u84 Z1036 84),Z4780,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1627,(R Z5750 u126 126),Z1627,Z1627⟩,⟨(R u49 Z2492 49),Z6854,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3593,Z7455,(R u87 Z329 87)⟩,⟨(R u87 Z1184 87),(R (R Z4989 u90 90) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 Z1905 45),(R Z5831 u112 112),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2720 113),(R Z6961 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3813,Z7636,(R u43 Z519 43)⟩,⟨Z1318,(R Z5310 u126 126),Z1318,Z1318⟩,⟨Z2066,Z6208,Z2066,Z2066⟩,⟨Z2856,Z7128,Z2856,Z2856⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z4514 u96 96),(R Z7754 u116 116),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1493,(R Z5622 u90 90),Z1493,Z1493⟩,⟨(R u107 Z2237 107),(R Z6721 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3103 u116 116) u128 128),Z7249,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨Z152,Z3417,(R Z7368 u16 16),Z152⟩,⟨(R u87 Z1082 87),(R Z4854 u112 112),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1748,(R Z5767 u96 96),Z1748,Z1748⟩,⟨(R u113 Z2517 113),(R Z6902 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z354,Z3635,Z7491,Z354⟩,⟨Z1201,Z5028,Z1201,Z1201⟩,⟨Z1969,(R (R Z5855 u112 112) u126 126),Z1969,Z1969⟩,⟨Z2764,(R Z6982 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z579,Z3866,Z7656,Z579⟩,⟨Z1362,(R Z5459 u112 112),Z1362,Z1362⟩,⟨(R Z2096 u112 112),Z6314,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u49 Z2895 49),(R Z7181 u16 16),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z775,(R Z4578 u96 96),Z7780,Z775⟩,⟨Z1514,(R (R Z5646 u90 90) u112 112),Z1514,Z1514⟩,⟨(R u107 Z2272 107),(R Z6766 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3171 64),Z7274,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3269 64),(R Z7305 u16 16),(R u65 Z24 65)⟩,⟨Z908,Z4692,Z908,Z908⟩,⟨(R Z1544 u14 14),(R (R Z5700 u112 112) u126 126),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2321 109),Z6806,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3501,Z7415,(R u84 Z187 84)⟩,⟨Z1111,(R Z4881 u126 126),Z1111,Z1111⟩,⟨(R u107 Z1819 107),(R Z5787 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R (R Z6924 u16 16) u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z400 u70 70),Z3715,Z7570,(R Z400 u70 70)⟩,⟨(R u84 Z1246 84),(R Z5244 u90 90),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2023,Z5988,Z2023,Z2023⟩,⟨(R u87 Z2817 87),(R (R Z7011 u70 70) u116 116),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z614,(R Z4116 u126 126),Z7694,Z614⟩,⟨Z1411,(R Z5499 u112 112),Z1411,Z1411⟩,⟨Z2199,Z6438,Z2199,Z2199⟩,⟨(R (R Z2997 u90 90) u126 126),Z7211,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,(R Z7330 u16 16),(R u1 Z41 1)⟩,⟨(R u87 Z979 87),(R Z4732 u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1609 87),(R Z5727 u112 112),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6834 u116 116),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3559,Z7436,(R Z269 u14 14)⟩,⟨(R Z1145 u70 70),(R Z4932 u112 112),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1867,Z5813,Z1867,Z1867⟩,⟨(R Z2653 u20 20),(R (R Z6941 u70 70) u116 116),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z474,Z3767,Z7599,Z474⟩,⟨(R Z1305 u90 90),Z5288,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2054,(R Z6076 u70 70),Z2054,Z2054⟩,⟨(R u64 Z2842 64),(R Z7059 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4430 u90 90) u96 96),(R Z7724 u116 116),(R u109 Z664 109)⟩,⟨Z1449,(R Z5604 u90 90),Z1449,Z1449⟩,⟨(R u43 Z2224 43),(R Z6610 u116 116),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3052,Z7234,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,(R Z7351 u16 16),(R u65 Z115 65)⟩,⟨(R (R u84 Z1040 84) u116 116),Z4805,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u64 Z1634 64),(R Z5754 u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2500 49),(R Z6869 u116 116),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z333,Z3601,Z7462,Z333⟩,⟨(R u87 Z1188 87),(R Z5000 u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 Z1931 109),Z5842,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2742,(R (R Z6966 u70 70) u116 116),Z2742,Z2742⟩⟩,⟨⟨(R u107 Z542 107),Z3820,Z7640,(R u107 Z542 107)⟩,⟨Z1322,(R Z5434 u90 90),Z1322,Z1322⟩,⟨Z2074,(R Z6236 u16 16),Z2074,Z2074⟩,⟨(R u64 Z2860 64),Z7137,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4544,(R Z7759 u116 116),(R Z748 u16 16)⟩,⟨Z1497,(R Z5628 u90 90),Z1497,Z1497⟩,⟨(R u107 Z2241 107),(R Z6727 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3111 45),Z7253,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3437,(R (R Z7378 u16 16) u116 116),(R Z165 u20 20)⟩,⟨Z1095,(R Z4861 u96 96),Z1095,Z1095⟩,⟨Z1756,(R Z5771 u96 96),Z1756,Z1756⟩,⟨Z2522,(R Z6906 u70 70),Z2522,Z2522⟩⟩,⟨⟨Z360,Z3652,Z7505,Z360⟩,⟨Z1221,Z5041,Z1221,Z1221⟩,⟨Z1983,(R Z5860 u126 126),Z1983,Z1983⟩,⟨Z2776,(R (R Z6987 u70 70) u116 116),Z2776,Z2776⟩⟩,⟨⟨Z589,Z3876,(R Z7662 u116 116),Z589⟩,⟨Z1381,(R Z5465 u96 96),Z1381,Z1381⟩,⟨(R Z2100 u112 112),Z6328,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u113 Z2928 113),(R Z7186 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z814 78),(R (R Z4583 u96 96) u126 126),(R Z7788 u116 116),(R u78 Z814 78)⟩,⟨Z1518,(R (R Z5652 u90 90) u126 126),Z1518,Z1518⟩,⟨(R u45 Z2298 45),(R Z6770 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3183,(R Z7283 u116 116),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3252,(R Z7294 u16 16),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4614 u126 126),Z7799,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1524,(R Z5665 u96 96),Z1524,Z1524⟩,⟨(R u45 Z2309 45),(R Z6775 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z174,Z3463,(R (R Z7388 u16 16) u116 116),Z174⟩,⟨Z1100,(R (R Z4866 u96 96) u126 126),Z1100,Z1100⟩,⟨Z1775,(R Z5776 u96 96),Z1775,Z1775⟩,⟨(R u49 Z2527 49),(R Z6911 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z372,Z3675,Z7527,Z372⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z5052 u126 126),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨(R Z1993 u70 70),(R Z5865 u112 112),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2784 u126 126),(R Z6995 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z597,Z3884,Z7675,Z597⟩,⟨Z1388,(R Z5470 u96 96),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6376,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2958,Z7192,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3274 64),(R Z7318 u16 16),(R u65 Z29 65)⟩,⟨Z936,(R (R Z4702 u112 112) u126 126),Z936,Z936⟩,⟨Z1573,(R Z5708 u96 96),Z1573,Z1573⟩,⟨(R u109 Z2326 109),Z6814,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3519,Z7421,(R u1 Z206 1)⟩,⟨Z1123,(R Z4892 u126 126),Z1123,Z1123⟩,⟨Z1837,Z5793,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R (R Z6929 u16 16) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,Z7578,(R u1 Z414 1)⟩,⟨Z1275,(R Z5258 u96 96),Z1275,Z1275⟩,⟨Z2041,(R Z6036 u70 70),Z2041,Z2041⟩,⟨(R u87 Z2822 87),(R (R Z7027 u70 70) u116 116),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4236 u112 112),Z7703,(R u45 Z631 45)⟩,⟨Z1417,(R Z5504 u126 126),Z1417,Z1417⟩,⟨Z2204,Z6466,Z2204,Z2204⟩,⟨(R u43 Z3019 43),Z7220,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,(R Z7336 u16 16),(R u65 Z63 65)⟩,⟨(R u84 Z1020 84),(R Z4749 u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1614,(R Z5741 u126 126),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6842,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z300,Z3572,Z7445,Z300⟩,⟨(R u87 Z1177 87),(R Z4979 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1885,Z5819,Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R Z6949 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3793,Z7614,(R u78 Z486 78)⟩,⟨Z1311,Z5300,Z1311,Z1311⟩,⟨Z2059,Z6118,Z2059,Z2059⟩,⟨Z2847,Z7086,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z4462 u90 90) u126 126),(R Z7736 u116 116),(R u78 Z713 78)⟩,⟨Z1468,(R (R Z5611 u90 90) u96 96),Z1468,Z1468⟩,⟨(R u107 Z2229 107),Z6694,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3070 64),Z7240,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,(R Z7358 u16 16),(R u65 Z126 65)⟩,⟨(R Z1065 u23 23),(R (R Z4833 u90 90) u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1646 u16 16),(R Z5760 u96 96),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2509 113),(R (R Z6885 u16 16) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z341,Z3615,Z7475,Z341⟩,⟨(R u87 Z1193 87),(R Z5014 u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1955,(R Z5848 u126 126),Z1955,Z1955⟩,⟨Z2751,(R Z6973 u70 70),Z2751,Z2751⟩⟩,⟨⟨(R u107 Z554 107),Z3842,Z7648,(R u107 Z554 107)⟩,⟨Z1327,(R (R Z5441 u90 90) u126 126),Z1327,Z1327⟩,⟨Z2081,(R Z6270 u16 16),Z2081,Z2081⟩,⟨(R (R Z2887 u116 116) u128 128),(R Z7173 u16 16),(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨Z755,(R Z4564 u96 96),Z7770,Z755⟩,⟨Z1503,(R (R Z5638 u90 90) u112 112),Z1503,Z1503⟩,⟨(R u43 Z2247 43),(R Z6748 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3145 109),(R Z7260 u116 116),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3261 u128 128),(R Z7298 u16 16),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4644 u126 126),Z7821,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1532,(R (R Z5670 u96 96) u126 126),Z1532,Z1532⟩,⟨(R u109 Z2313 109),Z6787,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z178,Z3489,Z7402,Z178⟩,⟨Z1104,(R Z4871 u112 112),Z1104,Z1104⟩,⟨Z1781,(R (R Z5780 u96 96) u112 112),Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R (R Z6917 u16 16) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z384,Z3684,Z7535,Z384⟩,⟨(R u87 Z1231 87),(R Z5217 u112 112),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z1997,(R Z5869 u126 126),Z1997,Z1997⟩,⟨Z2790,(R Z7001 u70 70),Z2790,Z2790⟩⟩,⟨⟨Z605,(R Z4032 u112 112),(R Z7680 u116 116),Z605⟩,⟨Z1397,(R Z5479 u126 126),Z1397,Z1397⟩,⟨Z2175,Z6410,Z2175,Z2175⟩,⟨Z2971,Z7196,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3278 64),(R Z7323 u16 16),(R u65 Z34 65)⟩,⟨(R Z960 u20 20),Z4712,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1579,(R (R Z5712 u96 96) u112 112),Z1579,Z1579⟩,⟨(R u45 Z2330 45),Z6821,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3545,Z7426,(R u65 Z237 65)⟩,⟨Z1130,(R Z4897 u112 112),Z1130,Z1130⟩,⟨Z1850,(R Z5800 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z6934 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,Z7586,(R u65 Z446 65)⟩,⟨Z1280,(R (R Z5272 u96 96) u112 112),Z1280,Z1280⟩,⟨Z2047,(R Z6052 u70 70),Z2047,Z2047⟩,⟨Z2830,Z7041,Z2830,Z2830⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4329 u96 96),Z7712,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1425,(R (R Z5588 u90 90) u96 96),Z1425,Z1425⟩,⟨(R u43 Z2212 43),Z6506,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3033 107),Z7225,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,(R Z7340 u16 16),(R u65 Z70 65)⟩,⟨(R u84 Z1027 84),Z4775,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u87 Z1618 87),(R (R Z5745 u112 112) u126 126),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),Z6850,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z321 u23 23),Z3581,Z7451,(R Z321 u23 23)⟩,⟨(R u87 Z1181 87),(R (R Z4986 u90 90) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1889 u116 116),(R Z5828 u112 112),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u113 Z2714 113),(R Z6955 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3800,Z7633,(R u78 Z503 78)⟩,⟨Z1315,(R Z5306 u112 112),Z1315,Z1315⟩,⟨Z2063,Z6186,Z2063,Z2063⟩,⟨Z2852,Z7112,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z720 78),(R Z4494 u112 112),Z7742,(R u78 Z720 78)⟩,⟨Z1488,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1488,Z1488⟩,⟨(R u107 Z2234 107),(R Z6718 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3100 u116 116) u128 128),Z7244,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3412,(R Z7364 u16 16),Z139⟩,⟨(R u87 Z1071 87),(R Z4839 u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5764 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6892 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3620,Z7483,(R u87 Z346 87)⟩,⟨(R u87 Z1197 87),(R (R Z5019 u96 96) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1964,(R Z5852 u126 126),Z1964,Z1964⟩,⟨Z2759,(R (R Z6977 u70 70) u116 116),Z2759,Z2759⟩⟩,⟨⟨Z559,Z3854,Z7653,Z559⟩,⟨Z1333,Z5451,Z1333,Z1333⟩,⟨Z2088,Z6300,Z2088,Z2088⟩,⟨(R (R Z2891 u116 116) u128 128),(R Z7178 u16 16),(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨Z772,(R (R Z4572 u96 96) u112 112),(R Z7777 u116 116),Z772⟩,⟨Z1509,(R (R Z5643 u90 90) u112 112),Z1509,Z1509⟩,⟨(R u43 Z2252 43),Z6758,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3153 u126 126),Z7268,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3266 64),(R (R Z7302 u16 16) u116 116),(R u65 Z21 65)⟩,⟨(R Z905 u20 20),(R Z4674 u112 112),(R Z7835 u116 116),(R Z905 u20 20)⟩,⟨Z1541,(R Z5696 u126 126),Z1541,Z1541⟩,⟨(R u109 Z2317 109),Z6798,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3496,Z7412,(R u84 Z184 84)⟩,⟨Z1108,Z4876,Z1108,Z1108⟩,⟨(R u43 Z1801 43),(R (R Z5784 u96 96) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2555 113),(R (R Z6921 u16 16) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z389,Z3710,Z7567,Z389⟩,⟨(R u84 Z1239 84),(R (R Z5237 u90 90) u96 96),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2020,Z5903,Z2020,Z2020⟩,⟨(R Z2810 u23 23),(R Z7005 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z610,(R Z4102 u112 112),Z7689,Z610⟩,⟨Z1408,(R Z5492 u126 126),Z1408,Z1408⟩,⟨Z2195,Z6426,Z2195,Z2195⟩,⟨(R (R Z2994 u90 90) u126 126),Z7204,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3282 64),(R (R Z7327 u16 16) u116 116),(R u1 Z38 1)⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z4724 u126 126),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1588,(R Z5716 u96 96),Z1588,Z1588⟩,⟨(R u45 Z2335 45),Z6830,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z257,Z3553,Z7432,Z257⟩,⟨Z1139,(R Z4901 u126 126),Z1139,Z1139⟩,⟨Z1862,(R (R Z5809 u112 112) u126 126),Z1862,Z1862⟩,⟨(R Z2650 u20 20),(R Z6938 u70 70),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z462,Z3763,Z7593,Z462⟩,⟨(R Z1301 u90 90),(R Z5280 u112 112),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2051,(R Z6060 u70 70),Z2051,Z2051⟩,⟨Z2834,(R Z7053 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u109 Z659 109),Z4337,Z7719,(R u109 Z659 109)⟩,⟨(R Z1438 u20 20),(R (R Z5596 u90 90) u126 126),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R u43 Z2218 43),Z6572,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3042 107),Z7231,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,(R Z7345 u16 16),(R u1 Z89 1)⟩,⟨(R (R u84 Z1037 84) u116 116),Z4783,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R u64 Z1629 64),Z5751,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2495 49),Z6857,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z330,Z3595,(R Z7456 u116 116),Z330⟩,⟨(R u87 Z1185 87),(R Z4992 u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1918 109),(R Z5833 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),(R Z6962 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3816,Z7637,(R u43 Z521 43)⟩,⟨Z1319,(R Z5312 u126 126),Z1319,Z1319⟩,⟨Z2067,(R Z6216 u116 116),Z2067,Z2067⟩,⟨(R u64 Z2857 64),Z7130,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z724,(R Z4516 u96 96),Z7755,Z724⟩,⟨Z1494,(R (R Z5623 u90 90) u126 126),Z1494,Z1494⟩,⟨(R u107 Z2238 107),(R Z6722 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3104 u116 116) u128 128),Z7250,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3432,(R Z7370 u16 16),Z159⟩,⟨(R u87 Z1083 87),(R Z4857 u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1749,(R Z5768 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R Z6903 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z356,Z3637,Z7492,Z356⟩,⟨Z1215,Z5030,Z1215,Z1215⟩,⟨Z1972,(R Z5856 u112 112),Z1972,Z1972⟩,⟨Z2770,(R Z6984 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R Z586 u16 16),Z3868,Z7657,(R Z586 u16 16)⟩,⟨Z1365,Z5461,Z1365,Z1365⟩,⟨(R Z2097 u112 112),Z6316,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u49 Z2902 49),(R Z7182 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z776,(R Z4580 u96 96),(R Z7782 u116 116),Z776⟩,⟨Z1515,(R Z5647 u90 90),Z1515,Z1515⟩,⟨(R u107 Z2276 107),(R Z6767 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3173 64),(R Z7278 u116 116),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3270 64),(R Z7307 u16 16),(R u65 Z25 65)⟩,⟨(R u84 Z921 84),(R Z4694 u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1545 u14 14),(R Z5701 u112 112),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 Z2322 109),Z6807,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z189,Z3503,Z7416,Z189⟩,⟨Z1112,(R Z4884 u112 112),Z1112,Z1112⟩,⟨(R u107 Z1827 107),(R (R Z5788 u96 96) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R (R Z6925 u16 16) u70 70),Z2575,Z2575⟩⟩,⟨⟨(R Z402 u70 70),Z3716,Z7571,(R Z402 u70 70)⟩,⟨Z1255,(R (R Z5245 u90 90) u126 126),Z1255,Z1255⟩,⟨Z2025,Z6000,Z2025,Z2025⟩,⟨Z2818,(R Z7012 u70 70),Z2818,Z2818⟩⟩,⟨⟨Z615,Z4120,Z7695,Z615⟩,⟨Z1412,(R Z5500 u112 112),Z1412,Z1412⟩,⟨Z2200,Z6442,Z2200,Z2200⟩,⟨(R (R Z2998 u90 90) u126 126),Z7213,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,(R Z7332 u16 16),(R u1 Z42 1)⟩,⟨(R u87 Z980 87),(R Z4741 u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1610,(R Z5730 u126 126),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6835,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z270,Z3563,Z7438,Z270⟩,⟨(R Z1146 u70 70),(R Z4935 u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1870,(R Z5814 u126 126),Z1870,Z1870⟩,⟨(R Z2654 u20 20),(R Z6942 u70 70),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z475,Z3769,(R Z7600 u116 116),Z475⟩,⟨Z1306,(R Z5290 u126 126),Z1306,Z1306⟩,⟨Z2055,(R Z6088 u70 70),Z2055,Z2055⟩,⟨Z2843,(R Z7062 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4432 u90 90) u96 96),Z7727,(R u78 Z700 78)⟩,⟨(R u84 Z1459 84),(R (R Z5606 u90 90) u126 126),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u43 Z2225 43),(R Z6612 u116 116),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3053 64),Z7235,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,(R Z7353 u16 16),(R u65 Z116 65)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z4811 u126 126),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1636,(R (R Z5756 u96 96) u112 112),Z1636,Z1636⟩,⟨(R u49 Z2505 49),Z6870,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3602,Z7464,(R u87 Z334 87)⟩,⟨(R u87 Z1189 87),(R Z5002 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z1936 109),(R Z5843 u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2744,(R Z6967 u70 70),Z2744,Z2744⟩⟩,⟨⟨(R u107 Z545 107),Z3821,Z7641,(R u107 Z545 107)⟩,⟨Z1323,(R Z5435 u90 90),Z1323,Z1323⟩,⟨Z2075,(R Z6242 u16 16),Z2075,Z2075⟩,⟨Z2869,Z7138,Z2869,Z2869⟩⟩,⟨⟨(R Z749 u16 16),(R Z4546 u126 126),(R Z7760 u116 116),(R Z749 u16 16)⟩,⟨Z1498,(R Z5629 u90 90),Z1498,Z1498⟩,⟨Z2242,(R Z6732 u16 16),Z2242,Z2242⟩,⟨(R u45 Z3115 45),Z7255,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3439,(R Z7379 u16 16),(R Z166 u20 20)⟩,⟨Z1096,(R Z4862 u96 96),Z1096,Z1096⟩,⟨Z1768,(R (R Z5772 u96 96) u126 126),Z1768,Z1768⟩,⟨(R u49 Z2523 49),(R Z6907 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z363,Z3653,(R Z7507 u116 116),Z363⟩,⟨(R (R Z1222 u20 20) u23 23),Z5044,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z1986,Z5861,Z1986,Z1986⟩,⟨Z2779,(R Z6988 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z590 u16 16),Z3878,Z7663,(R Z590 u16 16)⟩,⟨Z1382,(R Z5466 u96 96),Z1382,Z1382⟩,⟨(R Z2101 u112 112),(R Z6332 u116 116),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u113 Z2934 113),Z7188,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R (R Z4584 u96 96) u126 126),(R Z7789 u116 116),(R (R Z828 u96 96) u112 112)⟩,⟨Z1519,(R Z5653 u96 96),Z1519,Z1519⟩,⟨(R u45 Z2299 45),(R Z6771 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,(R Z7284 u116 116),Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36730 ok36730)
