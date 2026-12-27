import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 9371702673355143708688) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 918834385984782390) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 765686706665242632) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001391241) (lf 3490135) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060971) (lf 7600842268271616311320) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960662733) (lf 138546787582048) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722466349) (lf 134148203610124) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44533509398537) (lf 89619862126608) (lf 44533509398537) (lf 44533509398537)) (node (lf 1990835) (lf 774706003769131038) (lf 1990835) (lf 1990835)) (node (lf 1728659) (lf 1098994317488193556) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 7674692301558441803812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 999886538786652302) (lf 954870336271843392) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581245) (lf 9371873823335123632168) (lf 1581245) (lf 1581245)) (node (lf 1728715) (lf 130856849883184) (lf 1728715) (lf 1728715)) (node (lf 68727329366077) (lf 8560172059089269456956) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 1044928033423917192) (lf 9371810759746200797200) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 40136939708425) (lf 7600977398250670227520) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1153025967338799112) (lf 15638257831) (lf 15638257831))) (node (node (lf 909820593553129611) (lf 3309929) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 91277957943849737030778894) (lf 7379562404179991855128) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967755) (lf 1004407179635572744) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057627309) (lf 1044949469739221004) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704458261) (lf 954852741401444376) (lf 5704458261) (lf 5704458261)) (node (lf 16443220133) (lf 8855301933377975222302) (lf 16443220133) (lf 16443220133)) (node (lf 729111) (lf 1044957720103157796) (lf 729111) (lf 729111)) (node (lf 1085498367919587536) (lf 8781505954281794551846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 794689) (lf 109964249792584) (lf 794689) (lf 794689)) (node (lf 69823216672799) (lf 7600923344060025405484) (lf 69823216672799) (lf 69823216672799)) (node (lf 761933) (lf 1071972722408276028) (lf 761933) (lf 761933)) (node (lf 9445872513899808129212) (lf 1153049061109858372) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221666949) (lf 3326259) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350187) (lf 7526983234382605828120) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035209) (lf 1080969471202164800) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487591464) (lf 81367081844748) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 96216999387271) (lf 3309941) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189365801) (lf 918817893310365720) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523123217) (lf 116011630624780) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438291503) (lf 7010510426915794632724) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 86867861331998) (lf 10268893331) (lf 10268893331)) (node (lf 16577388711) (lf 1080950780041494558) (lf 16577388711) (lf 16577388711)) (node (lf 1630359) (lf 950373881725190182) (lf 1630359) (lf 1630359)) (node (lf 16980549861) (lf 9002857878166480322602) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274378863047984037892) (lf 139648916504672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 9372026947921477763116) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 140753059340392) (lf 876645) (lf 876645)) (lf 9445881521099197104318))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 756688306724732952) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634004080183119200394) (lf 1135019264605683788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 1062940778772611084) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140973581) (lf 3359103) (lf 1140973581) (lf 1140973581)) (node (lf 35737416572945) (lf 9372026936926361485336) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595529) (lf 1044957718626762766) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452463) (lf 7010510435711887654948) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671579283) (lf 900827139535339566) (lf 10671579283) (lf 10671579283)) (node (lf 12819259563) (lf 7527136365566029725736) (lf 12819259563) (lf 12819259563)) (node (lf 14564270233) (lf 950367284923760682) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543863466164312) (lf 1062957271447273520) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127005338443943) (lf 8855121781696298680336) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 954858784957300782) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1062924286097981448) (lf 1990851) (lf 1990851)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940892388331929636) (lf 7084333429808762830864) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8412670172895966150788) (lf 100063611977782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 882780298319101960) (lf 16443547845) (lf 16443547845))) (node (node (lf 6198790635083801870468) (lf 3408225) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637904994319) (lf 783709906099617816) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027697860) (lf 116009886015530) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110016824881924623227781164) (lf 1044938474622779404) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 114358941237384) (lf 878288798956634136) (lf 114358941237384) (lf 114358941237384)) (node (lf 1466517) (lf 7822203200455068467230) (lf 1466517) (lf 1466517)) (node (lf 102762974726248130400632852) (lf 950352990869733412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 1153024869706203172) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 8191210140077751713934) (lf 107215269396544) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2072765) (lf 92367030583336) (lf 2072765) (lf 2072765)) (node (lf 1663131) (lf 17181696048) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 8707800054874742849596) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1080943082923098128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 9298077853035035983936) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 8707800026287440527368) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 3244397) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105904783) (lf 864774697781821464) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297862) (lf 116008409006092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127393965) (lf 140753058463756) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235091) (lf 1080971123154092056) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 900806793335734302) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 1071979317867429924) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1990771) (lf 1153035864956862502) (lf 1990771) (lf 1990771))) (node (node (lf 303139) (lf 112163273048140) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 864785694508711980) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 140750105600060) (lf 16980353229) (lf 16980353229)) (node (lf 69826975227967) (lf 1153055660998295662) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 8855148807692109463576) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 1080969471739166784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 140747420631052) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113811198713999) (lf 3424633) (lf 113811198713999) (lf 113811198713999)) (node (lf 35737416622121) (lf 927825092565123096) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535388905489) (lf 130856044576780) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735787) (lf 6936741465019331723284) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546503) (lf 1080971123556745246) (lf 10671546503) (lf 10671546503)) (node (lf 1581239) (lf 7084333443002902364200) (lf 1581239) (lf 1581239)) (node (lf 6510288981) (lf 1071972720931880998) (lf 6510288981) (lf 6510288981)) (node (lf 8523817079) (lf 855787287454646320) (lf 8523817079) (lf 8523817079))) (node (node (lf 95119098552453) (lf 1144052856904466556) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200551768223) (lf 7379562416274619760686) (lf 140200551768223) (lf 140200551768223)) (node (lf 106994141370981130044981282) (lf 140753327874156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304359002305))) (node (node (node (lf 79790579942186610048679940) (lf 3391821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739125925) (lf 9371702677753190219800) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 9371900865823608832078) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 882798990016725004) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 3473791) (lf 26939175854089) (lf 26939175854089)) (node (lf 91882494649641645491191848) (lf 6420223629252828135454) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912724066449) (lf 1004393986301149204) (lf 114912724066449) (lf 114912724066449)) (node (lf 8855513644349823500462) (lf 6936741473815424745508) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269899) (lf 1135002771931029550) (lf 1269899) (lf 1269899)) (node (lf 16845791403) (lf 864783495485456424) (lf 16845791403) (lf 16845791403)) (node (lf 680011) (lf 1071972721200316458) (lf 680011) (lf 680011)) (node (lf 8523833459) (lf 140751447654448) (lf 8523833459) (lf 8523833459))) (node (node (lf 6715398561535624495238) (lf 6198817656675055681552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412161093) (lf 95665565466670) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 7674485120582419595272) (lf 7852597349) (lf 7852597349)) (lf 3227913)))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 7379562399781945344016) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528711) (lf 7527172407557188288576) (lf 4899528711) (lf 4899528711)) (node (lf 7449944167) (lf 140746615554056) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399558) (lf 3514795) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049810471) (lf 7527091320773662916632) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 950349690455752712) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 140750105313292) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13959831688) (lf 878297595049787416) (lf 13959831688) (lf 13959831688)) (node (lf 16443138213) (lf 819742000042917918) (lf 16443138213) (lf 16443138213)) (node (lf 8117540287063797563540) (lf 950357388916310052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 855775192826642470) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 794655) (lf 107215269593152) (lf 794655) (lf 794655)) (node (lf 16980091053) (lf 9372026945722454507560) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 1004407183125233724) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719069) (lf 1153049060572987452) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 9298239956233342550032) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135754527527676485877768) (lf 927847084408291392) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500754985) (lf 1153055654153191432) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 43433863553039) (lf 3211631) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458746023) (lf 9371810764144247308312) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092016033906830) (lf 116009885581324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368015970476) (lf 140753863868428) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295441557) (lf 878297595452440606) (lf 14295441557) (lf 14295441557)) (node (lf 11437260579116744491030) (lf 918821191845249054) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023641) (lf 950352991003951142) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 1044928579018031146) (lf 2007157) (lf 2007157))) (node (node (lf 1351843) (lf 113262784675918) (lf 1351843) (lf 1351843)) (node (lf 106115691307167) (lf 8855355984270085161004) (lf 106115691307167) (lf 106115691307167)) (node (lf 778319) (lf 1098994320306765886) (lf 778319) (lf 778319)) (lf 14093884494345342271550))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 6346436649659320827928) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 1144019866925072448) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 936838887815544844) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113810124955783) (lf 3539321) (lf 113810124955783) (lf 113810124955783)) (node (lf 62126769446959) (lf 954846690329395224) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 950349690858405902) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 1062930883168043028) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 12953510041) (lf 783718700582027304) (lf 12953510041) (lf 12953510041)) (node (lf 6510288969) (lf 140751649685542) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 1062952873400696880) (lf 16577880247) (lf 16577880247))) (node (node (lf 15369347237) (lf 6420151563962208682000) (lf 15369347237) (lf 15369347237)) (node (lf 4362592317) (lf 864786792409727022) (lf 4362592317) (lf 4362592317)) (node (lf 1876163) (lf 140753864745076) (lf 1876163) (lf 1876163)) (lf 1157564759124345024))) (node (node (node (lf 84122371432583) (lf 3293521) (lf 84122371432583) (lf 84122371432583)) (node (lf 129753983303844) (lf 7822194189957278826520) (lf 129753983303844) (lf 129753983303844)) (node (lf 100344827885064449117683724) (lf 1080980466318442580) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 1098971775351734284) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140957193) (lf 878288798419763216) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645356941328) (lf 7527028273677414498334) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1080978823360118928) (lf 950357387842568212) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1974385) (lf 855774093315014692) (lf 1974385) (lf 1974385))) (node (node (lf 499725) (lf 1144021519950659638) (lf 499725) (lf 499725)) (node (lf 1126004373065121946) (lf 8855337967672552390696) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1827037) (lf 116010422517808) (lf 1827037) (lf 1827037)) (node (lf 16980599019) (lf 1099008059235991600) (lf 16980599019) (lf 16980599019))) (node (node (lf 8486322024707295297670) (lf 711647912404434960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 7600923349557583544374) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 6125057697579801018376) (lf 7315693637) (lf 7315693637)) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 11342749833) (lf 864770299735310352) (lf 11342749833) (lf 11342749833)) (node (lf 15503843527) (lf 8855337980866691924032) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 8560136001704948105224) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3260771) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 8855256894083166552088) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 950352988990685192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 140750239547404) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7748434236364146507923) (lf 878307490654584856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2007229) (lf 7527136360068471586846) (lf 2007229) (lf 2007229)) (node (lf 729171) (lf 1004407181514620964) (lf 729171) (lf 729171)) (node (lf 132507057856721) (lf 7010609516003201613862) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 532505) (lf 1144021520621748288) (lf 532505) (lf 532505)) (node (lf 69823350956079) (lf 7084369473998944649260) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241820749) (lf 1044951124644003900) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527037) (lf 1153052359107919932) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10000343173) (lf 3195187) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 6420178589958019465240) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 8855392024062220468288) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 140747017928716) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 87420906365067) (lf 3441009) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664260774) (lf 9298059816646293913624) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434573) (lf 116010422517772) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 1153024868229808142) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080579607) (lf 878307491057238046) (lf 2080579607) (lf 2080579607)) (node (lf 11437512784544503480342) (lf 1080950779504492574) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728663) (lf 950362886608748582) (lf 1728663) (lf 1728663)) (node (lf 13724936101522781798484) (lf 7231970447087142141994) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1351717) (lf 131954482479200) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 1080958476085887020) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 1098994320709419076) (lf 2089183) (lf 2089183)) (lf 141304358887615))) (node (node (node (lf 10134610055) (lf 3178821) (lf 10134610055) (lf 10134610055)) (node (lf 33538393350157) (lf 7379454317788934766616) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 1144024264971386952) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110232232) (lf 140748494503948) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695672361) (lf 1080947480969609240) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901350691461164236816) (lf 122605076348942) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507191861423) (lf 8781505944386189901844) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10268876937) (lf 864785697394393132) (lf 10268876937) (lf 10268876937)) (node (lf 12953395353) (lf 7600878305864728363048) (lf 12953395353) (lf 12953395353)) (node (lf 5973286937) (lf 950357389318963242) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280365750) (lf 1071961172301299760) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88858040197222780681601030) (lf 7526956208386795044880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248559295) (lf 9371810776238875213870) (lf 17248559295) (lf 17248559295)) (node (lf 1892515) (lf 74770012012552) (lf 1892515) (lf 1892515)) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 3539285) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 9297933715856727310360) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 9372026969911710318676) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722712141) (lf 107756703318028) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5435957261) (lf 864780748316999696) (lf 5435957261) (lf 5435957261)) (node (lf 1378164161560985618) (lf 8855193846986918133790) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 696403) (lf 950373880517230612) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 1071946878650023972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4228112399) (lf 918841539252813888) (lf 4228112399) (lf 4228112399)) (node (lf 4362575917) (lf 8855355982071061905448) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 116011630624816) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 8707709977384637136946) (lf 2089211) (lf 2089211))) (node (node (lf 57727112241189) (lf 7084306408210998558736) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 864791192066850870) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 8560027915313891016712) (lf 6778560549) (lf 6778560549)) (lf 3293461))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 90117) (lf 90117)) (node (lf 57727649128485) (lf 7084324422609508073488) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 927841585239539766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 6936741458422261956616) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 3391835) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637904994343) (lf 7822203197156533583896) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629957) (lf 139646433427552) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 17180262412) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5436219409) (lf 79171280199696) (lf 5436219409) (lf 5436219409)) (node (lf 16308953267) (lf 9297933719155262193694) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 140751649538068) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 8560136017098110894116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 999903581552459926) (lf 105559559241763) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559213) (lf 954855486422417448) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 134154579509296) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 8707746011679214305340) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 918813496874467344) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 7822338327135587500096) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047))) (node (node (lf 3020005387) (lf 3342697) (lf 3020005387) (lf 3020005387)) (node (lf 105015105904807) (lf 7527136356769936703512) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 1044957718224109576) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127590605) (lf 1062963868517138444) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704425477) (lf 954870333587488792) (lf 5704425477) (lf 5704425477)) (node (lf 16443220117) (lf 864777997927317534) (lf 16443220117) (lf 16443220117)) (node (lf 974919) (lf 1062965521542905892) (lf 974919) (lf 974919)) (node (lf 1153054011731837136) (lf 9002866883166711824422) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6509764625) (lf 1135017070347386952) (lf 6509764625) (lf 6509764625)) (node (lf 69823216607263) (lf 7822284272944942678060) (lf 69823216607263) (lf 69823216607263)) (node (lf 1024093) (lf 1098994320172548156) (lf 1024093) (lf 1024093)) (node (lf 9335178535360133824700) (lf 1153049061915164752) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 7600770210677578252312) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906121) (lf 105561170116672) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205353373736) (lf 846758097832804364) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416622125) (lf 8855355973274968883224) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192783) (lf 116012436029452) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438094895) (lf 8707610881700160389140) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671562903) (lf 89620801650718) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 7084324435803647606824) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 1044951123167608870) (lf 2023575) (lf 2023575)) (node (lf 16980549845) (lf 1153024870108856362) (lf 16980549845) (lf 16980549845))) (node (node (lf 10773348921001831055364) (lf 139651063988320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105015642808479) (lf 7084369475098456277038) (lf 105015642808479) (lf 105015642808479)) (node (lf 942181) (lf 1071986467847127148) (lf 942181) (lf 942181)) (lf 9445881518900173848766))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 8855193843688383250456) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1144026463994642508) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 140748628738060) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 3383707) (lf 26939175854093) (lf 26939175854093)) (node (lf 62126769446953) (lf 1143997876692516888) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858284177) (lf 1071979316391034894) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773255855) (lf 7674593222366639472676) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671579275) (lf 95668451147822) (lf 10671579275) (lf 10671579275)) (node (lf 12819194011) (lf 7600923341861002149928) (lf 12819194011) (lf 12819194011)) (node (lf 778333) (lf 950373881993625642) (lf 778333) (lf 778333)) (node (lf 1693419988264484952) (lf 140750642249776) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 127005875314855) (lf 684626316250775568) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 8855392014166615818286) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 140746615259144) (lf 1597603) (lf 1597603)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 10920940892388331929608) (lf 783705506442493968) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1630279) (lf 1135007169977778230) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 936823494652854280) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 3440993) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61027123601455) (lf 9297942723055982067736) (lf 61027123601455) (lf 61027123601455)) (node (lf 1062970472298815690) (lf 116011093975100) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104396091627) (lf 1062952873400696844) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114358941237384) (lf 756694357796782104) (lf 114358941237384) (lf 114358941237384)) (node (lf 2007219) (lf 783713203023888414) (lf 2007219) (lf 2007219)) (node (lf 102762974708232082422267924) (lf 1004396186398179364) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107241) (lf 8560226089090658467876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253977) (lf 1080969474624847936) (lf 253977) (lf 253977)) (node (lf 16980091053) (lf 1134999473396383784) (lf 16980091053) (lf 16980091053)) (node (lf 2056347) (lf 950362887414054962) (lf 2056347) (lf 2056347)) (node (lf 14020088509751603462204) (lf 1153035866433257532) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 2483101701) (lf 2483101701)) (node (lf 10994736873683535806474) (lf 79172891050000) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729796874249) (lf 7822347334334842257472) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 8781587002582412951560) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167751181) (lf 3309933) (lf 5167751181) (lf 5167751181)) (node (lf 131404458746027) (lf 8855301930079440338968) (lf 131404458746027) (lf 131404458746027)) (node (lf 8191291231262545068174) (lf 116009482878988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167116) (lf 1099008059235991564) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295408787) (lf 107212585238552) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680295) (lf 8855337962174994251806) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 1098994318561935396) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 1153055656166457382) (lf 7852679219) (lf 7852679219))) (node (node (lf 319523) (lf 1135019269370642508) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 9298023798844391161900) (lf 17114341567) (lf 17114341567)) (node (lf 138553297895628) (lf 140752455172156) (lf 138553297895628) (lf 138553297895628)) (lf 14093884496544902529118))) (node (node (node (lf 2617319431) (lf 3244349) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 711652312061558808) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 9298239982621621616704) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 765702099425329164) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911371) (lf 3449251) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189333009) (lf 8855364980474223640600) (lf 26941189333009) (lf 26941189333009)) (node (lf 62128917192781) (lf 134154579509260) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 846758097833033748) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12282224791) (lf 107212987891742) (lf 12282224791) (lf 12282224791)) (node (lf 1499305) (lf 7527055300772736909352) (lf 1499305) (lf 1499305)) (node (lf 5973385289) (lf 1071979318001647654) (lf 5973385289) (lf 5973385289)) (node (lf 8121147447) (lf 882808885621522480) (lf 8121147447) (lf 8121147447))) (node (node (lf 11342749829) (lf 5829855753602429288464) (lf 11342749829) (lf 11342749829)) (node (lf 9371810785588483047582) (lf 7527136368864564609070) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 1099009165123027054) (lf 1892581) (lf 1892581)) (lf 141304358904001))) (node (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304812884139) (lf 6420241640352802766872) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551661581) (lf 113257751511118) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 1044928579017981964) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898505) (lf 3506559) (lf 44531361898505) (lf 44531361898505)) (node (lf 91882494582086001678942224) (lf 6715371534432717832222) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178579089) (lf 950352989795991572) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762365821102) (lf 8707628904894762926116) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 499739) (lf 1144021519413788718) (lf 499739) (lf 499739)) (node (lf 855787295240175770) (lf 9371810772940340330536) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007699) (lf 1071979318270083114) (lf 1007699) (lf 1007699)) (node (lf 8523833451) (lf 1062977062656868400) (lf 8523833451) (lf 8523833451))) (node (node (lf 8486322024707362447522) (lf 6420178585559972954128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 1135002771931267118) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1152999579059339272) (lf 7047258181) (lf 7047258181)) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 11342766217) (lf 7527136352371890192400) (lf 11342766217) (lf 11342766217)) (node (lf 13893181639) (lf 7600959383852160712768) (lf 13893181639) (lf 13893181639)) (node (lf 7986815079) (lf 7674647250169005228040) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379454317793767399556) (lf 3162467) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049810447) (lf 7600878297068635340824) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 1004392885984198664) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 1044939574134423564) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 819744752580083736) (lf 1204243) (lf 1204243)) (node (lf 16443138197) (lf 8855256897381701435422) (lf 16443138197) (lf 16443138197)) (node (lf 9003002018649834406036) (lf 950362886474530852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 936839987327270950) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6509813785) (lf 1135012670153392192) (lf 6509813785) (lf 6509813785)) (node (lf 1564735) (lf 7084333445201925619756) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 950367286131720252) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653533) (lf 8781713131959281877052) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 9372026932528314974224) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485861384) (lf 9298086860234290741312) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642341) (lf 78068546912268) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384938639) (lf 7600959361861928157208) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 122606955347980) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 936826793187737614) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295408773) (lf 864777994168983582) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 9371864810638310735902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777815) (lf 1004396186532397094) (lf 1777815) (lf 1777815)) (node (lf 66528306159701) (lf 1062942977795948586) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1368227) (lf 116561319559252) (lf 1368227) (lf 1368227)) (node (lf 140200686117039) (lf 927836087681400876) (lf 140200686117039) (lf 140200686117039)) (node (lf 1040479) (lf 140751649882174) (lf 1040479) (lf 1040479)) (lf 115457101795695841518534718))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350181) (lf 6420223625954293252120) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 9372081002112122585152) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461608) (lf 1044925280483049484) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 113811198828687) (lf 3187075) (lf 113811198828687) (lf 113811198828687)) (node (lf 62125695688721) (lf 8855392002071987912728) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750363153) (lf 1004392886386851854) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058031) (lf 140747420860436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1677893641) (lf 878297596123529256) (lf 1677893641) (lf 1677893641)) (node (lf 1581225) (lf 8855220874082240544808) (lf 1581225) (lf 1581225)) (node (lf 8120967257) (lf 140752454991910) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 1071960072789655600) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412490009117514285188) (lf 6715299469142098378768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592305) (lf 8855301942174068244526) (lf 4362592305) (lf 4362592305)) (node (lf 1925351) (lf 639585914816921608) (lf 1925351) (lf 1925351)) (lf 141304291885248))) (node (node (node (lf 92918464454791) (lf 3375445) (lf 92918464454791) (lf 92918464454791)) (node (lf 129754989961386) (lf 774702705234247704) (lf 129754989961386) (lf 129754989961386)) (node (lf 100344827939109294114947084) (lf 116556286394452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 140748897206284) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175837705) (lf 878294295977984016) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 7600815249972386922526) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 950362885400789012) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856946281) (lf 936838887815643172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 761917) (lf 900825489529700416) (lf 761917) (lf 761917)) (node (lf 1126003272882405530) (lf 7600977385056530694184) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1810643) (lf 116011093688368) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 140753326932016) (lf 2072827) (lf 2072827))) (node (node (lf 1384489) (lf 8855148803294062952464) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 7822284278442500816950) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 738665108900970504) (lf 7315693605) (lf 7315693605)) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1597575) (lf 1597575)) (node (lf 15637749925) (lf 8855301925681393827856) (lf 15637749925) (lf 15637749925)) (node (lf 13893165191) (lf 900825486644019264) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 8707709954294892953608) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 61027123585039) (lf 819738703118647320) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929465358) (lf 122604673695752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 936856480001851404) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 918841536568459288) (lf 1220629) (lf 1220629)) (node (lf 1351829) (lf 7600923336363444011038) (lf 1351829) (lf 1351829)) (node (lf 778329) (lf 950367284521107492) (lf 778329) (lf 778329)) (node (lf 141303419347153) (lf 8707709970787567370278) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 794649) (lf 918844288233209928) (lf 794649) (lf 794649)) (node (lf 69823350956063) (lf 819749696624312364) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 1044957721713770556) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131228) (lf 1153055657642852412) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074084997) (lf 3227955) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 6715326495137909162008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 954868682172563520) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 738671705165299724) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96216999387275) (lf 3457393) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071952929991475342) (lf 9371846792941266337816) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523155985) (lf 116011093688332) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826572574767) (lf 1153035863346249742) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1677910023) (lf 900827138461597726) (lf 1677910023) (lf 1677910023)) (node (lf 12282388647) (lf 86869472444446) (lf 12282388647) (lf 12282388647)) (node (lf 2023647) (lf 1004406082137194534) (lf 2023647) (lf 2023647)) (node (lf 139104664576213) (lf 8560136020396645777450) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 55528088969221) (lf 10939727968) (lf 55528088969221) (lf 55528088969221)) (node (lf 17114325175) (lf 94566053838892) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 140751649931332) (lf 1826975) (lf 1826975)) (lf 140204578824383))) (node (node (node (lf 11208351879) (lf 3195205) (lf 11208351879) (lf 11208351879)) (node (lf 59927477755949) (lf 7527028270378879615000) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772262603) (lf 954875277631717452) (lf 15772262603) (lf 15772262603)) (node (lf 1080992018976014504) (lf 91262686642188) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7600842271574514024582) (lf 3416479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35737416605713) (lf 83570937561112) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858317001) (lf 950362884998135822) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 1153049057888632852) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14563877001) (lf 878307491996762156) (lf 14563877001) (lf 14563877001)) (node (lf 105565331456152) (lf 819747497601056808) (lf 105565331456152) (lf 105565331456152)) (node (lf 8120901657) (lf 950362886877184042) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466164312) (lf 1098982770468175920) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88859811120685952419553314) (lf 7600743184681767469072) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17248559293) (lf 900815589428756526) (lf 17248559293) (lf 17248559293)) (node (lf 1990891) (lf 846751500762972168) (lf 1990891) (lf 1990891)) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 3359063) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189349415) (lf 9371720692151699734552) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871749) (lf 131949449314400) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 114354578391052) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 44533509398541) (lf 864770297789153296) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499315) (lf 756691606870229022) (lf 1499315) (lf 1499315)) (node (lf 1745107) (lf 1044951121959649300) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 1098968476816900132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86441664369572064459407374) (lf 927847087293972544) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389140541) (lf 7822347321140702724136) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 127558314950704) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 8707718990081450033212) (lf 2056435) (lf 2056435))) (node (node (lf 26940786663433) (lf 756683908678221840) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 9371810780636921724982) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 747672308155727880) (lf 15906709733) (lf 15906709733)) (lf 3375385))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 774698307187736592) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 954863183003811894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 7674611221371986198536) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941189316623) (lf 783709904489005080) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1144052852273938528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630956) (lf 882808885621522444) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 114908697059465) (lf 107212048171024) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548467) (lf 6715398556030482104350) (lf 1548467) (lf 1548467)) (node (lf 102762974726248130400632900) (lf 950350791846445092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 8707709969688055742500) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 999903581552459918) (lf 105564055797824) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980123837) (lf 8855392010868080934952) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 134155384815664) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347516) (lf 1153029269363392572) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 927820694518611984) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874309) (lf 918839883542921280) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1153029265873731592) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020038157) (lf 3178861) (lf 3020038157) (lf 3020038157)) (node (lf 96218744414351) (lf 7600923333064909127704) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 140751649439752) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 140751447654412) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981044251920580612) (lf 89620398997528) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443023509) (lf 9298023791147809767454) (lf 16443023509) (lf 16443023509)) (node (lf 581655) (lf 1062972118612672548) (lf 581655) (lf 581655)) (node (lf 1153054011731804368) (lf 1153025969352065062) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 6510092313) (lf 927853686511222860) (lf 6510092313) (lf 6510092313)) (node (lf 12953575607) (lf 864785692898099244) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 140750105501756) (lf 14832804045) (lf 14832804045)) (node (lf 9445872510601273245884) (lf 1153052360450097232) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 882795696851320965) (lf 3424567) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59926672416811) (lf 7822131139562495524888) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 1135012667535917120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 1062930883167813644) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938927759) (lf 3375481) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365777) (lf 9371864807339775852568) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395977) (lf 127557509644300) (lf 53331750395977) (lf 53331750395977)) (node (lf 110620845065368920025317422) (lf 1153012774004375572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893319) (lf 86867861594142) (lf 10268893319) (lf 10268893319)) (node (lf 135802505322663) (lf 774711501327269928) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002143725928598) (lf 1044957720237375526) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 855781789896425520) (lf 16443547861) (lf 16443547861))) (node (node (lf 10773348923200854310916) (lf 1135039060579942512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200551833775) (lf 7822239238048180518958) (lf 140200551833775) (lf 140200551833775)) (node (lf 876647) (lf 1099008065611399276) (lf 876647) (lf 876647)) (lf 9408965512754617893054))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477723149) (lf 756688308335345688) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928820162629) (lf 954876377143345230) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 93461709930508) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898509) (lf 3408255) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695639569) (lf 9372080980121890029592) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178595473) (lf 950349691261059092) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 8560036937906308562980) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302683) (lf 107214061436974) (lf 1302683) (lf 1302683)) (node (lf 16845889707) (lf 864783493874843688) (lf 16845889707) (lf 16845889707)) (node (lf 761931) (lf 1044951123436044330) (lf 761931) (lf 761931)) (node (lf 1693419988130267224) (lf 1044949469739221040) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 100617059360903) (lf 9297843639466133225488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 9371900848231422787630) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 639585917098639368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178761)))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 7084369458605781860368) (lf 11342766245) (lf 11342766245)) (node (lf 5302198343) (lf 1144014369366736950) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 1044909887320358920) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 3473761) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026184060943) (lf 9371729699350954491928) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 1004380791356112904) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873101) (lf 1071960072789655564) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13959831694) (lf 878294296514854936) (lf 13959831694) (lf 13959831694)) (node (lf 12685041829) (lf 9297942726354516951070) (lf 12685041829) (lf 12685041829)) (node (lf 134704470204565) (lf 116009482977316) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 7010528451209908797478) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 253969) (lf 1080971125838446656) (lf 253969) (lf 253969)) (node (lf 16980123837) (lf 1144006672785342504) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956932425629850) (lf 950363986925699122) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224768237) (lf 8707908141265799938108) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 1134986279256850448) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485877828) (lf 927847082797678656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 9002947931467330224136) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3342701) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 864774699392434200) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 122606552645644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167084) (lf 140753326931980) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268876933) (lf 1144021517937393688) (lf 10268876933) (lf 10268876933)) (node (lf 34638307581975) (lf 900806794946347038) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827033) (lf 140751649669156) (lf 1827033) (lf 1827033)) (node (lf 16846332147) (lf 846770192460939306) (lf 16846332147) (lf 16846332147))) (node (node (lf 352291) (lf 1144026468625399884) (lf 352291) (lf 352291)) (node (lf 106115691372719) (lf 9371810775139363586092) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 1044957721847988286) (lf 1826911) (lf 1826911)) (lf 14093884496544902398014))) (node (node (node (lf 2617368583) (lf 3277117) (lf 2617368583) (lf 2617368583)) (node (lf 33538124898317) (lf 9297870665461944008728) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769480) (lf 9372026958916594040896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388457) (lf 90163174998028) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113810124955787) (lf 3473785) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695688745) (lf 9298086838244058185752) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750395921) (lf 17181597708) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090799) (lf 855765297221992468) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282159239) (lf 1134996726899245086) (lf 12282159239) (lf 12282159239)) (node (lf 1499289) (lf 7600842277067709333544) (lf 1499289) (lf 1499289)) (node (lf 8120901717) (lf 1098994318696153126) (lf 8120901717) (lf 8120901717)) (node (lf 8523800631) (lf 936852081955274800) (lf 8523800631) (lf 8523800631))) (node (node (lf 15369314469) (lf 6198790635077291409424) (lf 15369314469) (lf 15369314469)) (node (lf 1581121) (lf 7600923345159537033262) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 140753461993582) (lf 1925349) (lf 1925349)) (lf 141304224686273))) (node (node (node (lf 79791760605869320014209030) (lf 3440975) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103365704237220) (lf 6715389545532692463640) (lf 103365704237220) (lf 103365704237220)) (node (lf 100344827939109294114947140) (lf 1135020364117311566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1062942977795899404) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288473615) (lf 3539327) (lf 3288473615) (lf 3288473615)) (node (lf 91882494649641645491191824) (lf 7084306415907579953182) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178546321) (lf 116008409235476) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762097385646) (lf 1153014974101405732) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 172045) (lf 878307492667850806) (lf 172045) (lf 172045)) (node (lf 1126004373065187498) (lf 7527172394363048755240) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1007691) (lf 1098994318964588586) (lf 1007691) (lf 1007691)) (node (lf 17114833147) (lf 1099005860212703280) (lf 17114833147) (lf 17114833147))) (node (node (lf 8486285992611741450374) (lf 7084261372214724771856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 1144009971320225838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 7674512142180183867400) (lf 7047258149) (lf 7047258149)) (lf 3326217)))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 7600923328666862616592) (lf 15637749927) (lf 15637749927)) (node (lf 15503794375) (lf 7822320312737077985344) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 7231970428395444469768) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 7822239225953552613400) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 950350789967396872) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 1062953972912341004) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422724115) (lf 878301993096364056) (lf 3422724115) (lf 3422724115)) (node (lf 1548453) (lf 9297978755151535980574) (lf 1548453) (lf 1548453)) (node (lf 9002984002601856041108) (lf 1004406082002976804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363537) (lf 1044926379994775590) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6510092319) (lf 1135014321366990912) (lf 6510092319) (lf 6510092319)) (node (lf 35738356211759) (lf 783720899605282860) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389402717) (lf 1004410481660166204) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653501) (lf 9003074060844199149628) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 6198817661073102192664) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 9371873836529263165504) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 846754799297871884) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81604190059559036492267526) (lf 3375473) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 900803494800850968) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523156041) (lf 14160363532) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007367613317292) (lf 140747018207246) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954846693886673028) (lf 864780749256523806) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578646) (lf 927828391100006430) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728711) (lf 116009617195046) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 1098971775351783466) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1400995) (lf 1080980471888609364) (lf 1400995) (lf 1400995)) (node (lf 140200686117023) (lf 954857685445673004) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 140752455188542) (lf 778271) (lf 778271)) (lf 141304358985967))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 6715371531134182948888) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181279307) (lf 918844281589432392) (lf 7181279307) (lf 7181279307)) (node (lf 8855486620552901755048) (lf 1062939679260966924) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416605737) (lf 954846691940007960) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192721) (lf 1004393985898496014) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735759) (lf 8707709960891962720276) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330573011789929414664) (lf 92369916264488) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581209) (lf 783718702192640040) (lf 1581209) (lf 1581209)) (node (lf 6510288921) (lf 116009885630506) (lf 6510288921) (lf 6510288921)) (node (lf 17114783927) (lf 1098981670956531760) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368103) (lf 7084234350616960499728) (lf 1368103) (lf 1368103)) (node (lf 4362575921) (lf 864786794020339758) (lf 4362575921) (lf 4362575921)) (node (lf 1990887) (lf 747672307484426248) (lf 1990887) (lf 1990887)) (lf 141304291786944))) (node (node (node (lf 110510650499207) (lf 3391829) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763674276) (lf 8855211858086892765208) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114897932) (lf 1135023662652194900) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 97859890708492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361882121) (lf 878297594512916496) (lf 44531361882121) (lf 44531361882121)) (node (lf 1378164161762451490) (lf 7822176178857304195102) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 1080978823225868432) (lf 950363984912433172) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129856946225) (lf 1044925280483147812) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 4093812749) (lf 900827140743299136) (lf 4093812749) (lf 4093812749)) (node (lf 1126004372394033306) (lf 7822338313941447966760) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1810635) (lf 122608163455024) (lf 1810635) (lf 1810635)) (node (lf 17114816755) (lf 140753461166128) (lf 17114816755) (lf 17114816755))) (node (node (lf 26940786663461) (lf 6420223621556246741008) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377215173) (lf 864791190456238134) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 6936714436824497684488) (lf 7852564549) (lf 7852564549)) (lf 3293455)))) (node (node (node (node (lf 1204363) (lf 3457321) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 864770301345923088) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 9298059838636526469184) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1153024867827154952) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3342691) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 9297978751853001097240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929432590) (lf 950362884595482632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 1062957271447273484) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1677893651) (lf 927831143637172248) (lf 1677893651) (lf 1677893651)) (node (lf 2007205) (lf 7822284265248361283614) (lf 2007205) (lf 2007205)) (node (lf 729159) (lf 950373881590972452) (lf 729159) (lf 729159)) (node (lf 141303419314385) (lf 1153024869840420902) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 532497) (lf 927851487487967304) (lf 532497) (lf 532497)) (node (lf 34638307647519) (lf 7379562415175108132908) (lf 34638307647519) (lf 34638307647519)) (node (lf 761941) (lf 1062965523153518652) (lf 761941) (lf 761941)) (node (lf 9445872513900345131196) (lf 1153029269497610302) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 7084261376612771282968) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 9298113881832055013440) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 747678904554258444) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113809185431691) (lf 3482023) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071961176664260750) (lf 7600977376260437671960) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 122608163454988) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856700463) (lf 6936714443421567451156) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3691192343) (lf 918841536971112478) (lf 3691192343) (lf 3691192343)) (node (lf 12819292327) (lf 1134993975838244894) (lf 12819292327) (lf 12819292327)) (node (lf 1826967) (lf 1004407181648838694) (lf 1826967) (lf 1826967)) (node (lf 16980549875) (lf 8707709972986590625834) (lf 16980549875) (lf 16980549875))) (node (node (lf 10773096719422698307588) (lf 13087211616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12819226783) (lf 1135001672419639340) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 140751650029648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099734106334))) (node (node (node (lf 11208417415) (lf 3227973) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 7600815246673852039192) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 1080976068271931468) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 846767993437601804) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 1134990677303361560) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595533) (lf 1004406080526581774) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485231) (lf 747687701318516772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 972861642219094152) (lf 864786796906020910) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819341483) (lf 9371765736944066543656) (lf 12819341483) (lf 12819341483)) (node (lf 14564368585) (lf 1004406082405629994) (lf 14564368585) (lf 14564368585)) (node (lf 1693419988264583272) (lf 936856480001851440) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88859811084653856798556166) (lf 7822104113566684741648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922748) (lf 918829987938271278) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 936823494652559368) (lf 1925315) (lf 1925315)) (lf 3293443))) (node (node (node (lf 110510650499205) (lf 3408215) (lf 110510650499205) (lf 110510650499205)) (node (lf 34637904994347) (lf 6715398552731947221016) (lf 34637904994347) (lf 34637904994347)) (node (lf 121510062301381) (lf 1135039055815114848) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930637) (lf 127550328537100) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3288473609) (lf 878307490117713936) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 9371702681051725103134) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 1062965520469164052) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 140748494602276) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87421577519247) (lf 927848738507571264) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107757) (lf 927833888658145320) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 129756532932656) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1153025970828460092) (lf 2056427) (lf 2056427))) (node (node (lf 57727649128487) (lf 8855193839290336739344) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840311429) (lf 7527172402059630149686) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 7674593206973476683784) (lf 16443580645) (lf 16443580645)) (lf 3424537))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 90119) (lf 90119)) (node (lf 57727649128457) (lf 8855211853688846254096) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 1080963973644025910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 846751500763267080) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060967) (lf 8855220865286147522584) (lf 61026184060967) (lf 61026184060967)) (node (lf 990906280989769924) (lf 122606687248422) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110016382146554406048989228) (lf 936852081955274764) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731948680) (lf 734173610880778264) (lf 9731948680) (lf 9731948680)) (node (lf 1466533) (lf 7084333437505344225310) (lf 1466533) (lf 1466533)) (node (lf 102762089264516544363790356) (lf 1004393987374891044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 9002857874867945439268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 999903581552427150) (lf 105559559266368) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1548461) (lf 1080956277062631464) (lf 1548461) (lf 1548461)) (node (lf 2056395) (lf 17181597744) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 8560226102284798001212) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 10994736874783114616866) (lf 954842292282884112) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 44535120437257) (lf 8855355995265201438784) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167521805) (lf 3195245) (lf 5167521805) (lf 5167521805)) (node (lf 131403384971431) (lf 7822284261949826400280) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 140752454746120) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 1062977062656868364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268876947) (lf 107212585041944) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675118133396) (lf 9371810767442782191646) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 974871) (lf 1071972720797663268) (lf 974871) (lf 974871)) (node (lf 1153054011597586640) (lf 8560226090190170095654) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 6510092305) (lf 954875284275494988) (lf 6510092305) (lf 6510092305)) (node (lf 12953575599) (lf 8855301941074556616748) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 140751649865788) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 1153051262549065832) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3473719) (lf 1105927) (lf 1105927)) (node (lf 33538124898341) (lf 711652310450946072) (lf 33538124898341) (lf 33538124898341)) (node (lf 7969930299079227113608) (lf 1144019866924875840) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404841) (lf 1071938082556772364) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113810124972175) (lf 3408249) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688749) (lf 7822347312344609701912) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 129756532932620) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361574202983892762670) (lf 765693303735009300) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10671546515) (lf 107212987695134) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 6715398561528040243240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1062965521677123622) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 1044932977064558640) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11611218085) (lf 1144046259834699888) (lf 11611218085) (lf 11611218085)) (node (lf 140200551833759) (lf 819750796135940142) (lf 140200551833759) (lf 140200551833759)) (node (lf 942187) (lf 140753327775852) (lf 942187) (lf 942187)) (lf 141304359002353))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421238059478307651596) (lf 9297915701458217795608) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 8855392031758801862734) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 846770192460890124) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973577) (lf 3441023) (lf 1140973577) (lf 1140973577)) (node (lf 91880723694654925561987088) (lf 6346436652957855711262) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178579145) (lf 950350790772703252) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 765702099828031524) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269907) (lf 1080971124630487086) (lf 1269907) (lf 1269907)) (node (lf 12013887643) (lf 8855301938875533361192) (lf 12013887643) (lf 12013887643)) (node (lf 1007709) (lf 1062965521945559082) (lf 1007709) (lf 1007709)) (node (lf 8523849851) (lf 1062963868517138480) (lf 8523849851) (lf 8523849851))) (node (node (lf 127005875364007) (lf 9371630615761105649680) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1080959575597514798) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 6936615357632695353352) (lf 7315726437) (lf 7315726437)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 819734303461523472) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912811079) (lf 9372080996614564446262) (lf 6912811079) (lf 6912811079)) (node (lf 1892455) (lf 1062924286098276360) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793297612932) (lf 3490145) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 7084369463003828371480) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472298815684) (lf 950340894362599432) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507057873069) (lf 1098981670956531724) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114358941237384) (lf 878296495538143256) (lf 114358941237384) (lf 114358941237384)) (node (lf 12013838485) (lf 7084369466302363254814) (lf 12013838485) (lf 12013838485)) (node (lf 9003002018649834406084) (lf 122606552743972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 846767993437683750) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 532511) (lf 105564055994432) (lf 532511) (lf 532511)) (node (lf 139101174472877) (lf 1080956277599633448) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810525) (lf 950363987596787772) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 8781695117560772362300) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1409392645) (lf 1409392645)) (node (lf 96218878664843) (lf 1143993478645809168) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135754527523827993837576) (lf 8855365002464456196160) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642343) (lf 1153035862943596552) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 9298023787849274884120) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 116009617113100) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855504637150434525356) (lf 140753461166092) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108257235077) (lf 878294296917508126) (lf 117108257235077) (lf 117108257235077)) (node (lf 65425170161703) (lf 7822338308443889827870) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777863) (lf 140752454975524) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 882798990016774186) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 417827) (lf 113260637192270) (lf 417827) (lf 417827)) (node (lf 140200686117047) (lf 918828888426643500) (lf 140200686117047) (lf 140200686117047)) (node (lf 794719) (lf 1071979319612260414) (lf 794719) (lf 794719)) (lf 14093884496544365527102))) (node (node (node (lf 4765048839) (lf 3350935) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723179) (lf 9371657641756916432920) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443753096) (lf 1135012667536113728) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 846766893925957644) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911367) (lf 3506553) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622097) (lf 9371873814539030609944) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843418129) (lf 950340894765252622) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735783) (lf 1044916484390125588) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6715326495144419672198) (lf 1135014319085289502) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953510057) (lf 7822203205952626606120) (lf 12953510057) (lf 12953510057)) (node (lf 5973385241) (lf 1099000915765919782) (lf 5973385241) (lf 5973385241)) (node (lf 17114783987) (lf 1044938474622779440) (lf 17114783987) (lf 17114783987))) (node (node (lf 11611185285) (lf 6346364587667236257808) (lf 11611185285) (lf 11611185285)) (node (lf 35738356260913) (lf 7822284274044454305838) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990885) (lf 140753864646772) (lf 1990885) (lf 1990885)) (lf 141304291885296))) (node (node (node (lf 79791760605869320014209028) (lf 3457359) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1062952877763674276) (lf 7084324427007554584600) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 1144027563506270286) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1071950177184858124) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 878285499884830736) (lf 44533509398543) (lf 44533509398543)) (node (lf 91882494649641645491159056) (lf 7379454321087469649950) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080978823360118984) (lf 122605479002132) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372022478413690945710) (lf 846766893926055972) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 499733) (lf 107214598307894) (lf 499733) (lf 499733)) (node (lf 1126004373065187482) (lf 900812290893873192) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 104576584825608356753915930) (lf 140751649718314) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599027) (lf 140753058463792) (lf 16980599027) (lf 16980599027))) (node (node (lf 8486322021408760414342) (lf 7822131135164449013776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 7379562420672666271798) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1153002877594271752) (lf 7852630117) (lf 7852630117)) (lf 3195149)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 7822284257551779889168) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 900825485033406528) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 7674692286165279014920) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 3228003) (lf 2885787659) (lf 2885787659)) (node (lf 61027123585063) (lf 819738701508034584) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465414) (lf 1004393985495842824) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 1071961172301299724) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422740499) (lf 864780748853870616) (lf 3422740499) (lf 3422740499)) (node (lf 1548437) (lf 7379562407478526738462) (lf 1548437) (lf 1548437)) (node (lf 9003002017000365523092) (lf 950363985986175012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347177) (lf 140748628820006) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 204817) (lf 1144019869408149568) (lf 204817) (lf 204817)) (node (lf 69823350956087) (lf 8855220876281263800364) (lf 69823350956087) (lf 69823350956087)) (node (lf 794717) (lf 950373883201585212) (lf 794717) (lf 794717)) (node (lf 139104664527069) (lf 1153051259596275772) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 6346391613663047041048) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 954868680561950784) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 936826793187459084) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81605370723237347941498886) (lf 3408241) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 855780147877691534) (lf 8855337958876459368472) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 14965669900) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 8707709957593427836942) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 864777994370547742) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 954849988864278558) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023635) (lf 122606686961702) (lf 2023635) (lf 2023635)) (node (lf 66528306045013) (lf 140748897255466) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1466531) (lf 1144030866671910996) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 8855392013067104190508) (lf 12819292335) (lf 12819292335)) (node (lf 1827023) (lf 1062965523690389572) (lf 1827023) (lf 1827023)) (lf 141304358953151))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 7084306412609045069848) (lf 59926672416805) (lf 59926672416805)) (node (lf 5167996939) (lf 927851480844189768) (lf 5167996939) (lf 5167996939)) (node (lf 1049465172316979368) (lf 1098968476816801804) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600770206283894702214) (lf 3375485) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941055115281) (lf 9371900836136794882072) (lf 26941055115281) (lf 26941055115281)) (node (lf 101553901350691461298454544) (lf 950352989393338382) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203907735727) (lf 1153024868632461332) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893321) (lf 107213658783784) (lf 10268893321) (lf 10268893321)) (node (lf 1384601) (lf 9371729708147047514152) (lf 1384601) (lf 1384601)) (node (lf 8120901705) (lf 122606955397162) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 140750105313328) (lf 16577781943) (lf 16577781943))) (node (node (lf 30239724216359) (lf 7379382255796850196496) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 9298023799943902789678) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 765686706262343688) (lf 1892547) (lf 1892547)) (lf 141304157569216))) (node (node (node (lf 110511187370119) (lf 3490133) (lf 110511187370119) (lf 110511187370119)) (node (lf 129754989961380) (lf 774702706844860440) (lf 129754989961380) (lf 129754989961380)) (node (lf 114912724082885) (lf 1144030862041153620) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 103358119936012) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 864770297587589136) (lf 3288473613) (lf 3288473613)) (node (lf 11289920813158002606098) (lf 756691605259616286) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728595) (lf 950367283447365652) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 1062939679261065252) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302559) (lf 918839888039215168) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 918826689403387944) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 122608297689136) (lf 2056413) (lf 2056413)) (node (lf 17114816747) (lf 140753863868464) (lf 17114816747) (lf 17114816747))) (node (node (lf 22542605918217) (lf 6715371526736136437776) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 8855301946572114755638) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 7674584199774221926408) (lf 7852564517) (lf 7852564517)) (lf 3277077)))) (node (node (node (node (lf 1597579) (lf 3162411) (lf 1597579) (lf 1597579)) (node (lf 15637749897) (lf 9298023783451228373008) (lf 15637749897) (lf 15637749897)) (node (lf 57729259987013) (lf 9371846814931498893376) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 7674701293364533772296) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3228009) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 9371765728147973521432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644899552838074382) (lf 1004406080123928584) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 140750642249740) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704425491) (lf 927848735823216664) (lf 5704425491) (lf 5704425491)) (node (lf 2007189) (lf 864777996316704798) (lf 2007189) (lf 2007189)) (node (lf 974937) (lf 1044951123033391140) (lf 974937) (lf 974937)) (node (lf 1153054011731837160) (lf 8707718977986822127654) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 794641) (lf 954873085252239432) (lf 794641) (lf 794641)) (node (lf 69823216672815) (lf 7527136367765052981292) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369933) (lf 1062972120223285308) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 1153035866567475262) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 7379409281792660979736) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668971721) (lf 9371900858127027437632) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 765693303332175884) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365063) (lf 3277173) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664227982) (lf 7822338305145354944536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434569) (lf 122608297689100) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324271) (lf 6936723450620822208532) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3691241495) (lf 927848736225869854) (lf 3691241495) (lf 3691241495)) (node (lf 12282290327) (lf 1144001175227203614) (lf 12282290327) (lf 12282290327)) (node (lf 2023623) (lf 950367284655325222) (lf 2023623) (lf 2023623)) (node (lf 139104664461525) (lf 8781496949281563050026) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773348923201055662114) (lf 138551552344160) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17114325167) (lf 1144008871808598060) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 1071984268823871592) (lf 843877) (lf 843877)) (lf 9445881521099733975230))) (node (node (node (lf 13356032135) (lf 3260741) (lf 13356032135) (lf 13356032135)) (node (lf 33538124849165) (lf 7822176175558769311768) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 112158239883340) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 1044926379994693644) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695672337) (lf 1143997876692320280) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858316945) (lf 1004407180038225934) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773452495) (lf 6936723459416915230756) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253979) (lf 878307492130979886) (lf 253979) (lf 253979)) (node (lf 12685041835) (lf 7379562412976084877352) (lf 12685041835) (lf 12685041835)) (node (lf 14564368537) (lf 950363986388828202) (lf 14564368537) (lf 14564368537)) (node (lf 1693419988264583256) (lf 1044942872669356080) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88859811120682653817520134) (lf 684626314640162832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 7822347324439237607470) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1044909887320064008) (lf 1925283) (lf 1925283)) (lf 3318163))) (node (node (node (lf 110511187370117) (lf 3424599) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189349391) (lf 7084333434206809341976) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 1144046255204073568) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930605) (lf 129749620228108) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435957257) (lf 79171279937552) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 7084324430306089467934) (lf 1466515) (lf 1466515)) (node (lf 1990867) (lf 1071972719723921428) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 7010609514903689986084) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 105014032031887) (lf 954868685058244672) (lf 105014032031887) (lf 105014032031887)) (node (lf 1423205656265465900) (lf 8855364989270316662824) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1826971) (lf 129757338239024) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 7674728343549600366652) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241161) (lf 756683910288834576) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377182341) (lf 7600977392753112088630) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p28395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x246048800b0125409630d85fb2051405636e86e10bc9404e17d836aa01b0bec1b746cf8d921b3c2f24ff582c602e40c0484990ae21226f4cde910e93eb6334823a9c5f221c716c8e311c138ae2d4869d0f4138a61bd88129c4716cc3a683970f59387e2d9874d07421eb2709c8db11b1381643a88db10c537f61dc814b1f5d37b62d9876710261eb446c8de991b62392413c61b0f79201644888049043223c44888ce902f238c42848138ece1e1a405c1431f5d1ffe2d283f10a211fc603586299026234c3f246278c52189c2a2432b8cde1b9a0ecc7790eaa1efa0e0c1b30c52409a002c7a51bee382c00282551bb9001e44887fe800b382c8128e0b000e387c1e980048377200440340059c16001c70f82791fea384c3d28df7035200146f481bb1bfa0acc1528e2b1c0a1984113882111aa20c417382ed03e6080c37887f083770cac0fa82e71066230c0dd81c0800b382c0038e1f04f23fd470987a51bee06a40028dfd065607d402682e71ff20762002ce2f1016230c002480b9c1609e43d28df7104620cc81782e705da38140f982030de20a9c3f8ce271f5a0a3e310902a800b382c7fa8e130f4a37dc0d4880b107640c41018e270c42001481881f30bfa194c38b828f1c51001671685f7000914362fe8652852717ec35741bb8b8606a441d82f4800f1e946fb80071c0a41540dd4007800e1e946fb82a31c1607d46fe41bb800e1e946fb81a90376230c4118e0b03ea37f415882af20990a3e3d28df703520a4a0ddc1bb10160a3a149c31f1fba37b2002c72b038a001417c428f8f4a37dc0d49033038906ee41d8ff51c261e946fb81a90b8606ec80a8dec83771e946fb85f71c5a17e471180070376170413c81a9008214342318ddd012e08a441388850fe202b470580070f4a37dc0fa80e3201a37f2003c7a51bee06a40038dfd05460ac41578e0b1c0a38ac6f4823f0526208c461880b206107060d4880b102e070400081d8800f404c70287a51bee41548098e050f4a37dc818828f100e37a446982b5000e38aa82ac23f1c15404e7fa8e130f4a37dc1558e0b1c561864809881311a6201c818825306ba385a818c7a51bee06a481881bca0a70b9c456c8ad1011413e310904ea0a31e6430186b2891f1894337848f03e1413e02d81f0800f1984003504d9c5637a4149c66105260264114428f809a0a3c0d4904d03ba16fc2e281bf20824112826c1a91026205446988d5100e20840df85c120892136459884ca097067c5305049833627ea823c61b0dcd411604c828f0451001e1488619000d410e1ef846b07dd41067f5880690c32214430503f8bf61abc2e98652a07b1054226503b83f237f27fbc6f31fed40e620b802487db0f7c28183eca06f0854805503584fe40be04c902ea0671e946fb9031806237727fac309060a3fd2817c1a9047e0892816c55d0a8940ae2fd8652a0531c2c32a502780be07ba44fc8c3113d207e0b481670049001e0d68813103e07740038228a04b03dc6ee47ef91aa1fba811c5a90f3d0ebe1d786e6a0430a9402d823b0ba607c280fc0e305cd40760b3836ea037204c4699019905e0b9a80bc6070d593fd67fa8ddca02b045417c4ff59fea37b2809c1ab04f2076c0ee832b009a387c1548de88ce319c42c650119ff20bba460c3df0bea140c1f748378aba144a241c48308f61632400c8d3106d1f8e3f188008fbf1f7c460500f9076230c4114ff78cba184434288a58b92229446988928f4b0c6c6f683151fed1e763ce85770f4940361578de8a0171884329440987c2102245fc3df07de1ce442f88b3117d402645688a68d6b197c0d6809708d61ad2803c05b03d940163f788ad91aa20c235ac6b504511f863f088aca007234c40950018c36194a7ffc0a705cd1f663ec8816913b17243f0889c9ffb1994333858c9ff70ba47fcc81311a620ba7fbce1702ea37727fac1751c2d3fce41782ea9fe32354410483d801600340f685d304751f6e3ed883c9fdf0f84021860d08093fb63dc87d48ff30f84021860d080d1f7e3ef87f89fd7234c40f483991aa20e2247c01504751226247857509113fa622e848a9fcf158422648ab91563f9644287f090bb230c42e4fe38362010c30681d29fc322a47efc8c310153f762f980350389225e3ec88970b913f6e04d866f04751ad6343881f11a62292358c6b10b9a1ad27ecc1ad009a0a3c0ee480391c6200a5a0c5ff0ca11e6e302879a965b012c30b81dc9657027c2c64af98c4a198c3774aef9192232c429465b8cb62bbc59686371655219e45e88668cb7196c57d863515f1196e31c863b1681196632d85cb0cb137e60fe81f51bf13efe2db8fbe9faf0a9c7eac66f0dd13f4e338823a9fa316e41e58d189f9f1df43bd85e49f9b3ee40c48fcb82c60092227c415082e07c2224c44f0a5e1122286c3e10a1a1824204466d8cda19ac2c64fc99112190e46d88748c83190c2df86409f8f058c0504fc588a611ba7e1c5b70826116426d84aa9f831dcc116838b06e13efe20984ae9f7b1de43e04fbb8ee61e8a376c45909091bae2dc87550ef21f14156837086db1bb42e986ea86d70db42c5836a9f73051c0b081889f6f0acc0f84fb58bfa19427d9c6910d4617927d8c6930d4a17927d7c1650305158e2ad875e8a3713e428d85630a113eb67158e290dea382a7d5c1a90381) (q (ReplayFast.packedGroup 6 0x14a243ec87d0a51438e30b81df8356077a838c5af20e140be2ae85a5205d43560a181828f6316cc3d845638e96158a5d3c5a7174d209e2dc8826a197158486a48c1806e2302827c1b3209d401e0d99006889f06cc2274fd78c4a3f5a7e9c1b51fa53ef62dc8fbc88030f84200440787c2101a397c4ff0e5d0466280811883a706c40e941ef836607ba0f8c1b303e107b60d981ec83d706cc0f541e9836607a228bc4fb0a2d144627d85108a2b13ec28a446187ca1182201c3e1080510161f08404895716dc255423b836a08ea256c5b7095912a62db84a8895f16dc25744b18b6e12c23e2c5b90f891ef62dc87bc8f8316e43e04df78f4a37da0c3c5bb030d06062dd8180830716ec0c147bf8b721efa3e1c5b90f8542561dc9094a0af1d3c82b4fb98b763ee2862c14102b906262dd8188a15b104c271844c9feb2e840124f29818a38160b283bd030b16ec0c24dfda1061d7a5d6c06302a92eae2ea865291c316543b3874911c12ea609e8338974f13ec39f90ac904f1d4c4134ba58d16215a5d1c61d0cad2e862dd8ff4973f140c6c14b9d87ce2e6633b84889727180432a4b439c0a10b257fc55b0e6a2564501d0870ec11bae375884492b702e405f802492b3156c2d18dfc8dd71bac5d2480b89da020c0ae854108991bae40586ea91c3154c47048e38e961d7a405c19117662bfa375c84517522eb43a482a117561d9c52886eb0a8e157c2b08ba3173a1cd431d880b0eb51bae3758ba491c342343c348d9918e1d6a43ac7490ece153439a875f1017231c46d887511b22d0a375cba9175a23845d38a510e92064457f85bb02ca050c405887707260ef45cc8b9303ae0b3437548e185421f4c5d68ba90aa61d241508bab0ece16cc4ac895b14a2067c0c88a0315fe16ec0b28143219621dc4058181218a2e4c5cc8393018e02e405f8b9f03ae1eb45d081e909d6238479488e3097a21cc46b8b9d1686435484b8ba2886312f421850e195de0f5a86fc1d71e1d437640b83d6a1b71dc43b785e4a1b315e42c587a290cb232c43250d78d2e1a2c2f250b789da42da86ac14321a7020c0ae50ab831e42aa850c76d07924282868c763118a433e47185b311c21eb241dc8c3107543364108762a197050c2dd80c5030205840b19085020d21164228ba4a09b16ec20984e3209943263a58762a0ef157c83b50c788b2122a283c4f90a0d43162cb85b30b76067c0c1818114060e4c06387ad1742238425b88e3110e16f2287c50f205e0fd435750c38c6e3dba860c3e91f4110c62068430a1731c2446488cb11711f761f4842c85430a840c790b88013002444287dca1771dcc85d50778e8641da85fc5fb0bc9144e27d85a70a2542f6276810ea1770efc85041d98b72076285ccba503220a8282dc41320b542de0418110a16b15040ae486b91c621aa859c77307124032503c2e305c2281a7d6c1b51f5942c61cf90a2a14316e485042a187120a82290c5210a3e0ce2817c4fb205d1ffe27d87fea14b068485250a18f8e1b5c3e048bb917a22ea375c5af0b76067c0c08a03015e031c8508ba085430a843758b0103422bfa857c6370ec51bae3b983c102ca0dbc0db86eb17660d6a856c3f50a1d429e1fe8044906f13ec2d38743106d1bae3aa86eb20a92ece1e085b910150a8615090a7176542ae0d08b00a15316ec4054faf8b763eba853c1a1177542960cc8a72a0ef13ec2d3907697672ea4150c2a1175a06845df42a194a21d245d982a0a147075c19c4bb38b6606740d081991602281453985bb02ca21dc0a1880b03022e6c1c983bd015e031c5ca8bb30592075c850c6c30f6229be14f88e9105b22f441642a1974a2bfc1508845833629ba150c773028605942dd87490b66067c43b8faf0302280c5cc8393077a02bc0638b931742075c36187b111ce23a446588bd108a20b419982a1213f0bcc1118372a13b13ec83b508d8ebe3f6e84688d88dd71de41dd8165212a0dc43758fdaa137156c2d184f902421cd42849099a10e1d7a6fec4f9024237f284bc1330256009284ac5bb029605940c450938b4e1e8a848c4590b19423e36b87d686770cec19347838b361e0a846c8db118d1e0e3b3874909f2153439a8782a0d341a43ad508b8aee15e41b7508989f237f639a850890ef16ec6fe41d9877607623c1c50910ea21dc46d8891118e239446f875b0f561bcc3c150878c86231a842c07900e200926f6c7491bd9387e3b38e1e9087238c42146dd8dba215a841ce2d118921ee471887b0a51215e3a787530bc9144e2af851290ab215c42a4b4591d221be45e886e95cf1d0c2d3879e94a329445a28ae6a1030eac83fc38507b92d160c88b44a0fb15345a1c5a309f21cd43c3816f0a11045e1998339022e0be2528cb43168a066c528907b828641925a1cb4303422d1283cc5bb07823eba83bc1310a2541d62ab90738c6a1d8a838c55109a216f2837c0c71f8541b627f858ca0d7139425750698a4610c282ec38520b941962dd9064a0cf14ec2a1906587523eba831c0c91f8541862c5879ea0bf232c42247fd91961ff282ec7730f3d205e40b88e0a0b71b5425450598eee1dd42f2505789fe1dd439750558b721de41e087c4a09b031c255503389f61694289503189f6144a817c3f10a1d40a62fd86aca04f13ec287488f9122223a20bc6630e160a4a049c4170a89) (ReplayFast.packedGroup 6 0x476625784ad0a82475e2c481888fff15743ff51d58cce11828e9c5d30ca143ce3e583b507b91ece361840d08a643cc3d9495ba37e256a8e8c5fb0441256e4ad8fcba37e061c0c281491f95473e42b87c2a39b02ec060802480e701ec0398024a397416436ec7bf0dba1f027e2c63f109e2042431c38518d110b62068b43085a218c434816d1f8947261d4816506dd471e0b28184a38b106c06184aaa3871f2483f4c0f810a303a8e0c7cd1c5546fe0b0814703053b66377839f0d863b628dec3ab07b942060b090809fb71d7c7ed878aa37708b413951b983162b6a8dbc5a90d521e828dac19f13c546ce31f806b23631fac45051af8ef2419c3df51ad82c216328d5c453093546a60cb819b141d469e0cb91a58336289a8d1c69f0f414686116836aa33f1dcc1b750ed829243b28cec0c5030931a61d483dc97cb31a435e8be4a3370ec40628186910322043b1519987ba0ecc3744aff8e962bfa8cbc16f1f21465606981848bb7176c3574f358d061e22607c64f09da1122468c74b0e92303a439c69f04ed1fee3fd88d110e63cb412f8e6491a308fc12a82531ccd21ce12382491ced1fee3fd8eef1c9a093477347fb8ff6392c12c8ee88ff7090c1208e4e8ec33d54740824d1e69146e2a99194883f13e420f887310f2190c43d87e3118e055421187608a17032408744218e9a2a6a20fc4f90a36142c21081550ff61f8c43d88d1083d10862108429229d38be3d88e2f0b5d46562a6855b15a110de21f84370a89187e30f861d0a89155656a855518e545be2fe916ea19f091c1298f369ba3433c2d74dc99b921e046e8519387d2141a6fec7671bfa1eb28c8c75f231f20842d7518d8e921d2c54f518b8e921d2c606518986de3f4c1b55187813209fc1125185845a0dc2424c84911d9460e2a687350b36448a8c0c53303053fc67f88830a2ff104c270844c974b1efc3e0874f174a1b3c8bec7410f3945ee36a90c2a19f433c44351798b521a7424251778e6a1d7a8bac4eb021545ce35d87b0a2e3026c01248a78136229a8b7c5fb0f3945b606984b0a2d7026c7e951698cde0a9c11d50178cd2405a8b3c4dd095945961f2858ca2c70eac36b8fbc883f107c3b051618daa12a28afc543031107960f28024a2bb0594859515b8cc617928acc2fb22af1de41b7515585661ba2769c23906e11b7e7b185031da51b6e36f86db0bc9454e3028404a2a3058c0668180a24f1ae43b38e2d224e1ebc0578393030d280e5018504a29f1d6c440c881119d4536053867d1d59452e3bc87c4a29314fc2265147882612a28a2c56d08e5450e1568fd4974b1a5c5d251418a62150c0ae513f89d61c9a89ec589091544ee2069020a1df16442a484c507d243ba89cc0c30049033e0c480cb8196033c01242f980b60be289bc63b219144d63b9913387121e8a376c4dd0dd944c60ba8786a25f1d34874506990ca2214834512d89da43da895c60d08112116437888c8dd721141ab86eaa253111c1f38506a24f38b443587670d721eac291849ca24b198c3575123a1321422890c5b3027a1d3444088eb0f55447e24b8b450f5544762a18182a237138487f51198b0e123288bc755078e1f1288ac063089544463b387492221444e1e080938ef21efa02cc0590125444635c87aaa21f00f4244510d8ada1eaa885c23706e144261fb8446a20f1d9c882c7490f55440e1b4858c90fb13e4226844908160f9c43e86430a0944063a487ac8cdb1b0c3d844a78cda129c23050ff882612aa87ec03d080541a639a863520d143ee2998188a1f3180c35650f7810a04427e4cfc90a0943d60c285430b161f12879cb45092d43c624e8b450f5d43be2838643111216ba5a1c59907d22d0c28350ed828e0092875c74921d31d9c3d650e782ca0602872c6090809421e8438504a187116425448ad9f5622b417850b18b221cd42d78fc90a1142060a38118a0d718940f8505b8012220a822c1bb05ed410e3b687bca043114c24b4fdda04e40c409984049fa315b43c44fcd88b212aa7dbc6bb073e1ec26fcc4790b192cb62098444940f00e401e8510829b053402b85448a1f13ec28748bf8bea22fa46dc5bb1f99202e2b0880a91ab0b8c86148d38e9a42c235ac2510d69232e2dd8fd09193138482d48c385aa281a45ec5b720d522ce3e49080915f168c71448a7836a4082451c1ab2089226e2f89042891f06d4247489183f637e241ec1ff165916f60da883c835306a47ee42f983663eda17bc1af05ed0bd60d782f4845306bc17c41dd835607720edc1ab03b506b60d68228844b06b4112422b835a08aa113c1ad044d0fae1ef83ea87df0f7c1f7450b89f2142a0dfc1a9037d07160d481c4893316c424c450989f21422282c4f90a0916be2d785bc8f5b16cc3d6417b8b6a05ea3d7c5b30f5d1eae2d987aa8f6716cc3d9449f8b62127a24ec5b10939125e2d88496893716c424d41c38352070a0dec1a90379220644888808fd3230c3f4487f91aa21fa42dc8d510b5202646a880891332354453481d917a2072294c8cb0a51221646588c88adf236c2b7486991b621a2415c8db1055213e42788a290e3221443847f5910a1fd23f5c8850fd51fde45987f69127234c449489591a622ba3f9c8d30fe5172644c85c89127224c2e448839136172243fc8950b9115be441856e8a5321fc29448819102))) (q (q (ReplayFast.packedGroup 6 0x32341a49280a4db07cc6d6c05b069207a266fccdf19c649bc9364ca19942081c6d64b05879e0a0c582526fa4de337c3bf83d10b720ccc04d928f192e1f4c6bd526f8efe16e43e98d8899c71dfc1e885b924d608cc199928f0fa635ec64b8d37193607dc6874c97992e07d40fd8c92992f325c1008d0699bf0a5466f926b0b7616e41e5829519b21dfc1e8833d0fa633546bd81f519a5337e66c8cdf079e49b4582828319c649bc66a4b058b7216ec5ec900d160949b62bf857d06e134be32e8686960b34bc5838397160934be1cd83a117850a56697857f0afa0dc469780af24da338c93782951a7a0a2469b4295852a0a146bb526da4da1dfc2dc92a306921f4a951d26d1a5e1dfc1e881f30afe15f42dc87d306aa0dbc183920f1aee346410181f50402328c69e520f8b76483a936cd2f07a235ec951900d8afe15f48064d53960e2f440c98a7e9a5f1dfc1e885b90b7649b41e5926b067a1f4c6bd8d531b1207d469752af9a2a35d40fa8d3aa4db0f6493652ad80aa07b2936d26d07a20d249514ca383d607a431080551945329e0f98ca6a54707cc6c48ca79a5e07d41008d53194e4a0602a81e8a4db15fc2be925d1af709a46bd52638c4207b26e4cdc91b5535ee6d5831d1b912be657c826f24da49bc6a24af98b6e16e49408af91a8b35ec9318d0704063512931c1fd03ea34826bdcd0f1af607e469b4d299a0e0a1c69443d187a20d4c93152a181be01240344b5da5422bf41ce8b5ca5430e8c1cf8aeaa53f2ba45a8819314a5498e93183d0a52f118c27752958dee0ba292cc22d04d90f469518387253e09b41b0925925420f441e98d749b5f16ec9544ce399c636bc14592969b5f4a546bb4ce399c636bc1448d80a557154460a5259a4b24aac0c8818b06ae2aa2955c5bb163e066c1ab8a3ca553063c953c1a1033a27c2951c387254a49cc951529d8b764a72952c57f0afa0dba950d29f070e4a846da52a38afe15f42dc85bb079608b41b952a18b721f4c43987d4a53f071c92c85bb038e4a760c781a115ed4a6e0c88c4286670a941995299809649fa94bc27905360a5c66c83331a6d4a5613c828d050e337c1998d3ca52718940f65291833e2c7a947c5b70b76014406d528d8cc206b2945c661044d3f162f686f70c223f140df52898dee184431f52878b721f3a942c33d07950a66026829924fd49ae2dc85bb24d60f2a941c34b03e14a0630d85b70b72198c38586e4a4ff18640ee527d964e49ee0c88c46a4f30e1c1b852778cc20a0404c92488d2b1a542f2526386aa498a93ac69f0fa949ce1a5834d24c549c630b81dca4df16dc2dc866f0c4a1bba936c5b70b7219bc30d86eea4d715fc2be82fb06e549a603587e91065499e427881aa4c7498c932c18b24bd498e2dd926195ee066c51a525f8322298292ec30706e5496e04c827f2493492417352598b762d946b5c19115d9149e3129006866716dc2dd833284fb09e42db85bb04fa0a246b58ce30667026c02d80da86630ccc2938330a4af026c152823aa4ab08fc929c02b1f55017e02f805b09553f862f9924f1fc21a1a928c61124a1492e04b924aa4a317b47e2924ea2ab198c312870f094a4552927c0311f55493621d8feea497198414082eb24933fc40d65245809a4912923c2ad0475401617590050159491630b8ff9850a0bac7fc81dca48716fc2e28686a483025c13d81aca33b0ec48ce47af8d861eba24cc40d097a126253cc19b14f148fe33186aa8da31b4420c84a8a47b169422c84dd0d320fe4242523b887a17fc01e8406a473154425e85aea46f154491ac5950b5d3fde2f38ff6a46713943905231954240bc551522f80b647ba916c8e911d621bc44784970a3a16ba915c55f00f204bc0ae52299cee3bbc1318f50880b00f42ff843d0809489e334860704d21aba912c6370c6a2dba911c19b147548860cd8a4ea43f066c52451b9a43e46e459d521f832248760cd8a4aa43718dc90cc2cd03ae3c52479c8f312ae068c4864edd917622326fdc5a70b5210226f9c6050c121e726f8cdf3040607f41038df09be737cc10281f91bf537ce76e8df2a42f097c0fc8e5aa42b3bf412f8e82a4273bec12f8e809ca7394c7818e8904aa3d3a729d2131cfa094c729521384be096477a4a6d9736066c53652118072023a907c1791616066c51c479ba41e1e6c733824b1c9d1e6e128879aa41f3a2c78282491e79091e123824d04be3baa123ce6d048e3952906c6070f39482e006801d0269005e0058017026948262a984cb2321481e385902aa40b00ec30381d2a40727ec0cb8a60a4030a9c0f551ffa2de194a774cf011d0e09547a6479b84c63ba239fc5a70e7e1e6c81351a9a3522a5a8c7d18f0ec53b760ff8edc94d72e540cd8a6a85f3189417c461d8c3a1d62210c7a7231a1082561d1ff099a135456151ff93c2132c4ec51fd8c9e45fa8fdc5930b5d47e61da895aa3ef164c26585ae819b03440668024a3eb06cc0d88220a3e700fc28b51818af2460428a51f1807e010c28851ef83e21d4c31287c4a3db01ec08851eb87e2303a8f4c569092d479e3718fbca3cb061c2c48541096145ae8b5836ea3c715dc2bc8370a3c308b413751df89da193c2264fb989da3fba3afc7670ebe420c3d548db8c4e07c220dcfb923ba062446d8589083612aa8eec541029212ac8edc45f0049) (ReplayFast.packedGroup 6 0x42642824497897a103424b44a78b1a027604e84a690271d2484688129b3f05942dd87730b5216326c4c3e107c6175c2e8855d1b11364627584869b13111422380850ca535ee2748d7a9b0b0f842af81310a21271e37384b092d7162c3d0496792d6271c361896692d71af435c896a9a9f164c9044d4586aa3512448cdf11a9e224477282011bfd36060c8818d120935160c88d449aff06e43cd8261048d0d8e1b1858c934b13746bf499d934a12dc262899c934b269425e899a9aff0f841f291789af70f841f180830ac2111a6bbc4e507ca0f8c8b04d538d3e0e443ce4d4f9be2383477a81f71e29352e0cd89189a8b062c4934d3d874e0f7222fc0bd08be12aa69dd23f0d5619943de4d378a9216ba596c4e1165907461c3822d03a209b23c5c3bf01251e163c285670f1534962a990b09a17026c3379246995b156c3a5813d21922be64628843066d28de13e83551a0e04e42dd86d38da628dc0cd8b008da706440c58a7284fb04e465686eb04fa341a366ca19184a132460b453d8da61b342f2433388fe3fba13ecd0b027232b437585b9063a14f40e98607066609f43e98dc88a7b0c6c656803b0a7a14b40ae8af89a3306445904d158016003406d4d0f833e272a685c357195a2be241ec1b7036a0dca2bec04d1ff115c60d5883c866715f42b887a3063a342c199825b04a63492685cd9f1aea095c68a43338afa15c46bf87a304c20cca65fc1990342291a656ccbf195a342c68781711ae9343e65f8cad1a1633bc6d783cd0b7216ec1ea83d305aa090c6c89273253a35741e582190552041a685ccb707aa32f265fc1390b7642aa656c3cd0b720c546568cbf1a1e098c6bf8d890f2a1f4a65fc31507a609541218d1906ba342a656c315196e32b41e9823f197e0d746594d33867a34a631081ea9a431cac1144d0799de32dc65e8253195933be6778d0f04b23452677c25504be35d2674c1c5100e20041144ce192ae25548424cdf8c02087466ec03b03a516b610b85ac99b3174c3574cd5863a1e7a669c2432495329e3108c969947066c5264ca18c4a07ba64dcb3d03162b7264bc7172055324e0c8893895f32be4643c18b03222aa209cc57f0afa0e1c09c822d24d92c56183826c961b18840f741e5845e0792582c79f24ea1e8a57cc5bb11972c7c0cd8a3c90972c741f48b168d6b17c435a45ad8c4214ee02a81ee835b197c0d64139870e04e21e8cbd1052b0644583427d8b7606a6622819583222c9209cc3d103e615fc2be85b90b7615c414a81a90272065429d82cb059a0c1c18e85ad191a07ac0f4827d0c42016c02a8ca107960f643cf837304d2041c38f8a308b5b04e418d831d060e14ec0ca829507a215f42dc85bb0ae24a941e583d90f3e16b40eb8d3b02de33a22d6c5bb1816064458a427d8516323413e453b832a04e414a85b90b760c1c18e92a5079615f42b8835507b21e7c29d41958692065229dc5bb17d62c340c98a8a832b065409c857f0afa0c1c19e836e832b04e414a857d0a7614f42b88307063a0d340ca834724d609a43d18c450537066c557419587a206a41648139052a15f429d853d0b7615c4183831d068e49ac13487a317d60654586413983520f4457c829b255e212c1a4834d027207d469483d50b76354a09cc3d10352212c1a68349053635143168c97255e2be42db85ad0b7216ec6438d4b160a40349358233251e33541ea8bd117b22c1c53f8bcd17aa154c3a48139092a2202425c3d103520a6c9578295047a16e42dd88cb03ea324c1e58d3d079e212a649c1a907a20a6c46581f5255e0a5411e83cd1926212a582c28d050233549518d32909715fc2be836f06fe0c2c184884b1a9e33a47ef85f7006a0712465c3d103520a6c64b92af15f215fc2be8d291a0e232c1aa8c931a320dc4119928f241e334a465c5b90b760f2c58288ca99270f64653429b83e60a6c0f581e90c42015464d8d21040e324a64dc1f304060804651429b867a40320d4c29b052a0f4411e857d0b7215c46c487d50fa61bc434f87a31afe0c7418f8af91a1e33bc6c085f30352197440887e10d090a6e14d83d10afe15f46c08af9060e36146c44c8d8c4a07aa14dc3d106aa15fc2be829b19b2323469b8d8907b20dbc1b883070136343c94781f719350cce18e8d0e853736241ec8d770536483a14ac33319c20a543bf92871b110a5614a83d119ba323466f926f1af6325c947809b04d94a8e04d928ea4df337c1e8829519ba323466a81f51af6334a66fc3d1052a3374646857f0afa337c66a81f519a6338e183836e99bf33741e88295191a15fc2be836f06e2026c9478307192d337666f8333852a33746ba926f19c60cca937cd75052a33741e881f306920ccc6bd92af1b5b016c0f4433387a215fc2be836f06e208cc1838333251e325a670c29507a215fc2be8cdf191a33846d68cd503ea334c183836f1af70c1c2bf857d07b235ea6d6c57f0afa36b4947809b24db49741364dad87a20a5466f8c8d19c2325c2bf857d060e36b46bdcd7b06e536b61e8829519be32346708c97060e15fc2be8d8587b20dba670c3d1052a337c6468d3719c236b464d81f71a1e0c746c48d850e2e1e046bf4dad852a3364947809b04e61c5c6c44ce19a8a0c6c6778175196d32360f98c8d1b5a3362646c1f324da32346708621069207aa646c1f3040e)) (q (ReplayFast.packedGroup 6 0x20c2b08fdb03222fd409f874b0ebb21f4316875b0eba231c08d92b09fb70d346434b998eb6280c46383e70c86384c5cc908902de1e1215cc18f190e0ae40c88c368573117c2d282b91fb61f5c2af818f06ae04c432c9031032231049128edb0632465a8bdd17b18590ae60c782b89fb704c43ff4daf8d4209da69dc18f0322305a4a7c5b708b248f43688fcf0b1a471440f475da11e253c223445f8316063c22f81911552309461b875d188219f41a68bf50e96153439a85a31fb605bc8c1475d88be063c0c88c370a9a1cd427c85a303162aa42da875d17ea04fc3a58d3b09da020c2b0887d0c5a1d6c50188c507ce21ec20584469a771d2c61b854d184a36bc60b475d831e062c1a68aa88adf0af428cc05b03dd117e0c7931d0fae321c0c88357069a30946208b6517ea19f431b874b08be231446688431c5a22ec8518e1f17a2311c1df8fbd0d6e1b8c38184b91859117e6438131031e0644612931d18820d341ab8b6517ea1e2c31b867d130a26242af85a302be1f5c2da913721921d7460b85190e62020c8d790310a2a4504847857707ea0fdc0128d3b188e1d9c70f88e50ade114c61684e308bd34ee69d92c91f4d43362d786370e96433298ec18f190e0ae60c88357069a04c45b28bf50e961e2c15c88c5226e4c6e85b8c1685732fd45b289851312210c7168e1f188e0ae4851c13f073a428a98cc6050c06409a15ccbd10eca1b5c1df8753228201c484281ef046e0ae298bc55b0e96220298ac7ff063e40ba7e6c4df1f994c4e06484aaa62313b422652d58ba61ab2962c08102214ae62628c14a4eb1d2c8c84de9a1d637a495c51938cfe3e52880c3fb090d2d0e46f888f20e116662638b4280db16642a684f9027e1d2c2da863b24ea44dc44088c5118e103c4218e2d0c860cd488091930ed601b2363c63724ea4b1420692d50e661b1a962c557258944de2ab9136a61f13ac088478b82ce1e2a986c4eb091122c611c836a915702b445586868e8b0efc1c388b087f31d141fc8516a48f13ac0864b9d973a1e128a2c45909be122a461c8c3248e45144fe494f87ce253a985c3bf2609170e11485c3038945de2a69176a613016c06a5307869607b2982c387234147c61fb8a0723e2011289dc4b522754ae62cd92b8a60714d42c65301843e044297fc5952323154c8c8524589da1c9a458c22d23c501b608a806c8d8f19e492288b10d8d4bde97b858ca3fb3a0c70880df1d69476e04391fc80ef01dc8ed43bb8eaa0eec8a552fd8c0a100297dc74b1fb54be620984e317451d063a0873d0bc9280e2a68a02a5ef1de459592f586e24bce3398460a5e33f3c2c652ef8c6a4032976c1c706b540e61f190389687166431a91931686190c29188c720e91cee86d873aa5d715c408b52e98c0a17ec22243c58eaa0f143e252e78d0211ca972c64f0e414b8e11f8f08a5c317ec32852df8ae2012c3f852dd8e6a1e1a96dcb510586294296cc7530f894b5e2718fbea5ab18d42638706a3471db43e391a28e771e843cf873b1f614b4e08884a5020d189e31381eea48317442eb86528eb3175c2f0875924814b4630f8650938f175c1f185dd07ca271a967c44b0e32111a891c54d22454b3684188e2a257010c89550c18c6a43026f9cdf308014b2e0eb8caca593209c32952c78d021c223abc4410cb11d463ab87511f614b1626390b880bb07a40f5805d0c4d4b0e30e8436a5831a0416f80a91cfd4afe3e783dc8bb7173c2ed4475836206d4136447188e2159423a52bd838e09b27d1c6351f454aee0e38276a573153484452b780a20222296c52d0b194ad622984b70d8648b43d852b3896e47ea958c6432111458e3e591628187030c0875139817a44e2957c0c902194a961198370a547180c3a3529d9e863cdc1298eeca51f1b6406484ac9b9316dc2098dc8a50f08b415c52758c7616641f4894e8d1f1a3c2f241e5857e079415e52738756024a937c4b7185d49b63b38dd0a4d7104c22f4fc9898a0fa47e485aea4ab12b4258841309e92cae2dc877916560dc2287c7a30aba143a925ca0702b9491e46182db14a142e685c8762a28b0b8c16e8a508acf159c8a252458cf619e443f50598c8e193482c4bfb8e961d245fd524187c613f42a250c58abe04a4862494f8a9a253a3c5c2ff023101be36b806f0f8e1e2a907ce810a06390208cc14102314826272850a9f430fa431d8fa0a16b3d2c7aa85031d95423e29790b49747113422385ff08111e2e39287230bf62e8a3b2c3bf0f16423c8a5406f8eda1b5c3e387bc80db1cdc39982290fb61722000c06d000201ba3aec75d0a3e1d92903c74924031ae4843c7b1168a46aa4a7d0870ec925364a6894f004946be0a2807702b945e61de8faea1ff138c87f4daf8b3e0fa46d7515d82960f0c0c344af81921b8c2574fc584063f127f0c2631fc145660fe92448ebf1d243af50738aa241ca04ec57501392d0e2a58b42990f063c64350b1848649027dbc74d1f6d42ae0a38180a133080492a508d878246ba2aac51b0aa940b61dd9158a01b156c8644d378b2234da7fcc7671c453bd630d92069dcb18949004dff87724572464c5b91191226e019889a891f0a9c24747838b661e0a5d3c55d174d2b9e3b9838915cd37c61809056911b41c4268888d11761c223a7c7530e9e416436787c09b9313ec8164daf8e6a) (ReplayFast.packedGroup 6 0x112a903c4b9240d4cee3168762a67318b48c7c553231d030e27180c2a66f06445c452dba5b60b2416a8b9481270f040b280931f7a150c6858188a66b0b3478848218aa618d483888210eb5237646e888522ed4cce2928338a497157c097924a821f050c5d08181021e058484253318092009c06f806aa41317ac2b883eb10b62052130c26124114cbe1e0816525ef1de42dc92f6a2bf129c8af522f82ca1de482a8d0b06e147be8f7922f0292062284ec55f21394cb60629094a5e321ac71692f0a653075c14f46658cd219941b853258406493a991c09501594c86026828503b948a602a820f011d0986130922904a60954745522984c239fc12f922884c3098413182571ced482699092091c9a0994914520984b64822990cef71caa096478251bb871646ea98dc39922e54c4e1e6806ca1471d2c85153038eaa1f12978c49d0936148c88652c98a8206025a2c7b1168a127a95ac143030d49be1cf81d71e41485e3bc87bca35f0cf48d751dd813208928d7c2af041a07a2339c673047502762c4809c9db70e1476d50ab8ac246ba834c1612155107e2ac841e8a97152c8344ce181023382446c253242d1ece25a87b2828f051c8ee46cb8e4a11fc38f45b588b21dcc41e869d09ba1b2c2da87a30c122232935c71d0e2e122291ec6a109ce122a912c3bf2295482612e8e4ea3830f941f0848c9d671d9c3c44e379c6e03cc7594edb8ee6470260cc6e31fb5028611b80a085733b6c15c8c189db7134476d50c38cfe1e22365c77d0d9616dc22c84dd2606430a257c4e3095d459e271926a8c97192c8b351a18ee644d438d879e87470e8c87551678c8a1792239c68308e545960578498a2c31174050514189fa4592894c24d1e6d43067ef924ea123424450884d518311c0e31a8702a123134c2688a1aa0db287c83b8a169fb703247d0c4df1c4f1164256485f8d521e8a3fbc7f710bd35ee27387209a7711648b3484589f616dc22c84dd0da22112464c5b721211bb61fd85108b6b16dc22c84dd0da21bb434c868d0b69136e22c84db228d22362db86d10b69211691e92f08b6b17947e7906c8a17116446444f989ca458215cc4d1244904267138f0b03ee3c9a036c1090aae321c036818f057216d483b8fdb0a1602040c88bf5186e2d9409f874b09f218ec8648881118a102c2068843185a428c26f845926262f42285cfdb0572321c83b818f03222fd461b84f9108a310499281090c6a1d2c09f855700da063c2da9327110223142068843185a428c26f850b17a121160c782b9190e064483b8c3709f23f6c5fa91a10211209e31a888c821301b469d84e9190e15840418827108a063c2da834d03222fd46208c37027e15342ce810902364c942a684f90e9618dc7d04109831e321c03680830ac20d345fa874b130a05042748d7b06ae46bc8478b65088e4c9c1f988c5004a210c851810901762f427d0d3271102231c205864322513b6e2618c12908b0ae483b8c86904f321c0c781912635200e39888e28d8f164c95a4599899649ba219c8450b5d057e82b86ce80db321c0c782b920ee057c21981911306261c6128c37188e1664904808116ca3f6c5fa83a100d916660af818f0322309464382b920ee30dc2198c4106ae18d43ea841d0cb24304201812d1d5205b476d443382be155c64382b920ee063c0c88c25186e0fa44018827188218d4263859900c602042198b6510ce233489b4599831e321c15c9077032230dc0af8c25104e3104401876d264a131c31a874b027e0fa427c898713061e9c2ab85b5226e231446685991102210c43388bb0236103420790a30866450461686c717a207ec37192c90671209e15c818f190e057c0c89077186e30943b6841d0f8e482403c808108062d947d088270cae0e248b752098572063c643815f0322200c83b8c3709f24686992874b027e155c0c785b50c7644dc4628881108610348518c2d24122f42401c34d17e9057e64382b920ee063c0af91a11a760d345fd8191186e311c5fa854d074204fc85b8c412652200c716817b0f6202bc35b86b925ae30b28d0cc87031e34ec9908191184a3104992818f190e0d345fa874b057241dc61b854d071218dc99388c5119a210c45d90a317a24c8c8d086eb26164cae1168b14a217207c8858024a653231499293278c6e4322992c35716c905060a0812702b94c8e25984b9095e30b2990d0b7190d38ae3b687c71c554c7e0908508a63b1aa41c892baa5930e4c3e247bfa062145c2ae8fee8e9f1d3c3df52c787f6145a958c4d109963042912c4bd185d47c63028408a3430b6496351978be606fa8bdc5a92269453e1df914587164682844c5a92111439628890e5206143463a490d0a12716a43549144a1131a7489a478b824e1e2a82dc561025e47c276ecedd0e0d387e1a582f88247048c82d4b9983f64a62257c413095d21f60db81b506d51d763a1909288bf032436c88bc8573063c15c819118890ae60c785b508be0ae427c87350a9a321c43e819118823f6c5fa813f0e961d7426f84e9185a305c2068635229d1d762a687350b361d7460b863517311d762a687350b36020c2b0875c90fb117c15c854d0e6a13e40c784eb10fa34ec0c88fdb17ea1d2c70f88c511c5387e09f85b51c5a21ec70f840b081a45ec623487d88be13ac64382b90a9a1cd42cd818f0b6a)))) (q (q (q (ReplayFast.packedGroup 6 0x443635c910ca737066c4845397834224e24a5c19b122124ae9cb894b137a06840cd899120f624aa9cbc19113794e4e2818ed4a717007c00d8a17272203629b9c56107c20f8c2228447010e49029aac73513654c5e2ae85a707c21d0c813520d833e27724e4c3530cad26de4db8735139126d64da87351389268e39a89a2935b1cd47d44971939225c44e189ad136e1d2c25b8e3aa3f747ec69b89a6a31306744ee50738e9641ca8a0c13d262d3f260cc8928925b06644964f25818a230a75ecf431eae09147cb4d8589d63af246cc5a51b091e1e3c38e1311b136062a48fc89aff35144a348f19b02251c0cf88f0848f35fc12349b185c60f5a4bec773127d247e4d8891f034225f249fc5bb02ca450248fc9b10322066c49f907b123d3c8e2af9392886315442184f2180fa044278fc66924ad25ae2bc896a97831dcc5e04f0d986a1af45ec4ec1833e28825e0d08b0f411a6e2d390268d1f1a6c3474a758bd210a41f64a6b833e2742487c31d241a074a332c66520f63ca45354665a73e2944194827903ae0ea49c2890f273629d478882cd0cca1f2c0cd8bb88ccb075c78882cd1e220f6c78c827902ca471c9aa80b923120bcc18583311e46417c3c088e71e3e44bc3328bc104761c3478682811e4129ee3a58a778c6e4e5a53ad39b07520f6c53a91c720ce48ba53ac39f2742243e528907b07520ca49cf8279270a075c4878f25073e423453d490fa0f60ea4487839f14f6419c8e383db245d243e9cf83a920f6243c4ad8a51065209e49c281d707b63c6478882cd14ea1f2c53b8a7314f64e2c9b98a7102de04cc76053a5818e41342c48184a74700ec04753a183362efa9cfc3a927360f6c43e539d836a06cc06283b1056d4e6e1c08c68a72f130c8c75355a7160ca453c9355272e4e661a987d4a72f0594794877314a20a841d4838510fa0dbc9c28309060e1e6a9aaca7910c64d529cac5a911914e2e53c938b0f9a218a9c5ca7926ab0a849c5935506ae29ca9aac1990dd54d4626186b926a9281e1cf86c6829b05345038088977b0db47ba43bba12a05941dd87791a164d42581c589090929e65de8b0314f14e4e098851496074e4c581819117794e4e9c9907b0dd54e4e0d08bbca56b0f2406292b4a723050c8bc538f81a6381297dc54d0e6a4bea9c6c74d0f611e0e09087828f671d341cf87b2a35b14048d6538b83421baa1d6c3ad25594e2609e88d2a04716ec1d481650b1a0dc404f823a8bb71dbc81185da8ceb1b2433a4ee184063b829c3c2b11919410e19e8c8c908b16944224d3d870a34f20f5c1eb191a1d4c821538583d636b40f485d700163f2a9c1c4e1228d1fde2fd870b0d59049628185f1022a049434187f6a703157c81343ed806e0fb20efc04b0c2e07fc0ef405380a6055c0444d21822a34829bfc03d22a5288e05280ab144522fe2818037117d4df60d08c62a3e7010c8f9537ba1da1512260c40d09821272878c6c321e14d569aa8d36a6b315b49ac53798e9a4dc29bbc5530e9215b42b28dd0a6eb1d249b84521a0be14829b9c5531bfb1cd43a48dfc9b7f1bd437e8dbe9e6b168c1be8f34a6e348e43619353910e21ac716910da21a125a603c5a90d524d4a589c1210a0d2a665898c0715314dbe062895b140e041a603c19b180d4c7e2ce931ea6db0ef40c34bf78b4e1632589cb1326da41ec5fb536d8342301a9a1c14317424d0c8424b13980e0644589536b894a0db27ecc1650ef20f041b848a3a0063fac7ec85c511454da69b48ee303fe04229b4c1b9040a042231ec1dd24ce18f29b3c7490f614b660f58c8d25b14d961e480d30f8a161c2c584b10a8206229b1c59b0e6a37b2994c2cb26514d863fd826d0dd54d7e02d82a503d14d760db81b506e9230e0a1818081cf230c37580e716ce0b7c4fc40e785ae0b6450d40e181ce03846ec4ee784a23b9a96ac5cb25a90aee0d981b505754d6e6f280f11c654d5e0cb8a0aa54b2c2c0c58a84a49f009440f92a4a2fb1a5c8be50c38b521aa489a4b0d842a2c32513c5f304c6493a50bc14321cd148e4358e2d2042148c3d548218e9220824eec9dd144d27be2d1837d218527769ab8a1713ba41ec4f751a587620f724eed1a513b936ce6d9805d1e4927be0c889ee9f8305947e053598a46127a7e0c3bd1f8149e61169278868f0d2c1a353578342289a9aad2f1110d4d4e3b9838b0f414d4617d8374a69f1a642f253038296060a1a3d3030eaa149c1a3534d85d220cc3ec8298a6970e9c11d4ce98b82171c67453498f720ad41b652a7854a188480352918bfe101a765c43908013afe11e86ae8b87208c7ef883b0b853af635084889cbb0e9c9824e4f887a4cda71ed0e7079538ee39a92fe93db27b40c7818d032228624f6d2a7252227b23cdce3b0f3605b40b78e5d03ea39da71dce3d1c7605c475e4e3d9c7a05c476581f51d7d38f672081f51c791e6e0b6816f1c9d091e3cd824704ca093c72553478dea34ba21fc43f0cb1070e2fb803503854cde2ff8656a32b0ec48ca4afb97122bec0cd8a6495f72e2499b8afb20f606845b45345876a470a087c0c709ca043a9a1c105240305840c04145828a02fc0c047df8972480239cc73913be06745544739833e06844ea4125822a140c39581250fbe1ce23fbc1250fee0fba9a0c503117f1cac45f533f9c3a10a47c2533d882a) (ReplayFast.packedGroup 6 0x7c06a436386ca0d8a5d5c02701ea01aa5d2c9651552065c50c496583321ce24afd20f1cf1252e0b29156926338b488348f592ca23d40d0895e91eb23d4498819112c923d647a89650116031c1d481870286252a47ac965033e23d2595c3c1245d2c4e01692088b3f16a42cf4959804e4a8207fc0ff12b121ee120887a95ff13a479046758eee19d24e7c7cd1a79271e2a78b12818701d406149c584aa4c922c9c5931b0126de1349016936b0ac482147f78cc61fda2fac54f263d0fb62fa83ec936700ec91449ab842a34ca4d2c9c7011502762c0809c813f027c9794673813e19ca2dacd7701150aee15290070ba6495a0f2c2bb03c9143e2d3850e8b3f26942da44738b3e11ca4d3c3892341149e0b48b2a875b02148ef42178c42085c1d685ac85670acc2934967832e269a0d1c1a31452065c56c41a38346067c4f041a38346259a4d3c19b1459268e4a989cc87e70fdc1f985aa8ddb169437646df8dbe3dda4d0c9a113463bcc0fe8f0a934707e40fa8f6493433c9c78982031dc5267e2dd858d0a72060a4cec66920a125f60da800d003e026c7e54971833e273a4b6c5f324a5259e0cd8a2892c3158403f815c92b303f40788e7a923f247c4a9c1972095247e82489cc92232c94479cb1d0e6a2c8a465cc87197e232a46ec5cf175521ee140928a90f30ea406391c68fc71f1c5d247c18dc64d923b1c76d0f8e1f023afc06d031e23f224ed355137d022e24e808b1a8a06444c4449d831e022a20fc06d13d9022e045849d124e1d8c045849d124e237420f893f136604840098023026a247c2ee85d707524d144e1887712de065c4828f291db2259220fc08b093a249c46e892b123e16c44df875f1366048439a895910f21f8c0cc89890ab60f841f1887720ca25bc29981370e962bfc20f81550c5a44544d0475f81161274493875f0ec706644c4475f922223723acc7350ebd127624e88dd20f6050c04585bb1256247c1f284fd1312270c3a48877272242a43ac89650726151c2af8561125a1b0c4d989a111d237f443789bf227648b224ecbb311b9022e46e849d20f6022a2b6c56d20f9163e3a5813d10f510ce183889083df409c192851081170ea48e3843310ee163c00f801b01b2004c00d808b0bae17441a981ef0cae23cc4488307260a074a219c3a907020f742c7801b00260ea41a9808f0ba2175c32b91c7015e2444219887702ca46740f8906707c2259c3e587631b0a074c448819b12191d8e4958553123e26744b891fb0e92221c44592f1110a1b0c3b189530c7625824b3c5dd0bae1f3c374914a886705948ce891f07ca13f46cf934510c6165c3e6896708652446832853307520f841c089108b1f24ac48f83a90b1e1cc44be90650a6625b41d491c720ca14cc4cf862d0aa60f842eb85d107020d4c3298c690f9a1f2c93589b70e921d8c467888f2566269c39a89aa933f0f841f18445020a112a4bec19b11dd163e4be858e91df067c477497d870215741d483e1122324444b6c38107c21454813891b8612422a488c911063e1442488c30b2115163e0cd816507c20f942f084fd07c6175c2e8801b0b1e367c3a3887720ca2454299819f11de4674274891103e2111c22280850912243464b81d71e55163e2cb891f123612dc495887724ea245224ec8dd0b7612742c781a11a96050c2af88770eb124fe2d3897c8b1f24ac4b6858f0bc217444be8747093a1f4c0d08981132a1cd449f895f03364e4448c496d893a268a49fc91f0bba175c49f458f8342163a49fc2790d861bbc7d4492d8d860e643d8458f923e24ac24e892d134617842e887470fa6163c29985dd0bae26044ca873522f21bbc4af86c31f5124b62c78533093a0594495891f07ca13f46cf81a112f226643a48dff12da281c4af83bd0305163e2c7849d0b5606842dd8dff0eb2050c6a5458f8b1e1274495891f07ca178427e85d11b3e1f4c3a3892d134606844c0899512ea1cd43b384bd247234944448e1322623ac2496c93f07ca13f46cf858f093a24ac2a9891f125a12cc27385af1112384c4cf89a3834226624cfc6b9131a26d471489c4925b24fc24e85bb123e0f8400983e30036111422388770eb2050c49686b9133e3ca4044864f1f922632496c92d1331267e361895f0332244249fc92b07ca13f46cf849d0b1e0f8400985dd07c6175c00d893f133e1b9437784e7088a111c3278f29271602224cfc5e10ba21d1c3e9855307c20f8c7d489b70e92267c47388eb110a223c2d784b3267611124cfd1070342265249fc5e1125617441f284fd1b3e1d1c24e87d30b1e247c49f8fa9136e1d244cf93532471267e4d1899e927f12742ee85d70dde0ef48e383bd0aee05941568375060a478a24ec16507c20f8c00f801b07821de449f858f274e41e40c285330a8602bc88990550eca1f5c35b871501b21c443868445261a10ce4958553093a267421953ab8782059488e8764a74f0f9427e8d9f274e06844bc53a78782471c48f892b0aa64acc443886b096e02bc8d586b713374e9c82a449d923e26748d5849d081a266a9d4d113274f150c83c5397a72e251a46ec9470342066c49c8355121122be39a874911ba22ba916cd9f13511eae0578a168a4702bc978451f8b26114c91685230f56221c28f85aea7431c3c3868ea501c63da2886c74d22194e7e35c874d0f55)) (q (ReplayFast.packedGroup 6 0x6bc673802f008e35240f984fb1a0a095410182011a86325491d8d3f0bf2071440887e1136a351c64484671a821c643ab4c899a0a339c01785f9038a203c43088c11a9a0c6430a49b58dea197423586868b8f06d427f84fd0b8d0a4e231846708d6347469187190cd209ac14941af82da06ba4b4c58109f615cc89587f90872122a309c1b509fe13f433486070bc906be0f98047044a00d40da858309fa14042b98cff136a06e464485cb0c4233ec1038613191e0c7418a8cf1007601546808cf3035e1cac0e9802504b209a404d822f19fa1e8c6678781051a25a47fb4c89844a00d44da81b50b0613fc27e85731912323c1038cfb063a0c543008d0119e6179412c866919fa1e8c3c0823514f132260da84fd0a0200ec2c88055046e00924dac1f3036a13fc27e84fb0062339412a8203040233ec64792a70c4248ec6678cf7012a038c2fc81c5101e3f940568b990b8f19a485f4047844a00d4023816d19ca171c0f981f50402339c64787a98c4a0a9c95645c7844a00d4023803102da339412a8c89199e06f440388090fe620c44da8ce70f52171a644c16d044a00d468587a9870e1ea2114c1f5045129d60fe84d6936b02540718285009a02d40c7901e8b8f18941539169091e005498344d98b8e3442023c225006a19bc0da8c89060e0c7418a8c99136a05c46c58da319e6366469c81fd0c2e011c66d9321102a20e46904047805e06d43378c891b3213f427d85010136342c0e780251a42011c028883f05ea21843f580f314ea01ac26c8d92936b08344da4cb19fca20fa64cc315060e16142c1836e991313fc27e861b0c0217925ccccfd08d633da5c8c25504b2344a5c7c3870dd506b682081ac961b198c301878f0d5921c60ba8d12844b0894182883a806300c40178ce490db17b42f48d2a907705b43d4c17119e5089611287a89047129438a93488f5305b4678464182da339230ac1751a71184e1838ce4855f0cf41578dac844b08942c283770b06427a2e1c625056207c22c8c20f2559076e30c81da845703ec6cb422983fa347a112c243012e1644114822b062a0c746798d391b4609ec690900f044908ae6828d1319ca09ec18c82251a56208c41d8d208453090c04b81b9006208ac08a82288b2316441218097045200bc08a822b0b86344c41183191076171e6908d2a8b8708948c3827919a2170c2948d268b87189470f9006845733a42e1822a8453090c04b8cf319ca0c640188d010bee07144038feb045214a467f459182da0c5467942f5862a3272114cfeb100208ac11291870b8e09ec17a82290652045466782f919cd0c8669c8d4d06423412294c281251900d62948035062a3422294c585006a34242c1925c89b310743fc44d78c2e4c821e2c03d23e104ee2f681f90c2e18fa01ac035027633ac0b68cb0827713ec2808159007204d201acd55193200ac01a823d0402356440388111012400c4278831078a358c080813b1ad21be424f82eb1a6209e41458d5f135635942f6842b251104ee64c83c51ac6040401582011ab220244188811109e203c43887eb006a08f464484f709ae3594380842b02760bc40d2800089af32641e28d63020200ac1008d59101e1fac27d861b09ae34f40d980111a62012c035841d084e4a446b044d7806a06e413843c5993200ac1008d59101220c42c8841d0c2a35941e2871309ae335c07484d90a5234c226cc035047a06e414282e7079a13641378d6f07221f5a26ccd650c364b8226bcc990b2218546b283c50e26186c20e802b0402356440787eb006a06e4252861309e634c406e804b04e201a40cc819b09ae34f41a98984878b32642c886151aca107401582011ab2201c8018d69093e136469880e9042a188466b84d7078a1bd46b34591993200ac1008d59101e1fac01a81b91a4a335c658827101e601ac0258d310c8235942fd8719206d0f166b284b3193200ac1008d59100e400c2c184fb1ad2127c6988d6f042a188402d8b0d03da1c745c2833d078a2e1c5c88b8f0b22357c3d4918e8c83355401a823d037232c413891551ad21bdc9284615806a06e46ad82708c27085415945298e26085432c44d9805608046ac88091062201c8018035047a127c69882150c42135c6b386f505d609e4146900719ad135e2fd87190ca9127e1438b9882770404100802b0bda1c042158d250c7e190426b806b0002136430886150c26156c229813b0a5221b424f4d5b89f610742148d6108fe4bf26acc035047a06f26a2c61b1a792c4e2148b12806b35546a28035063235b201acd55006a09546584035806a35520dfc0f305d609e494140358bee35140df8305062e080c0fa82011ab233ac6b28d3119321cac01a81150b5a07141949044837f17dc0df88071002356c1828d589ab70c5c6908cea9a8b35146b282031ab6094c528835307aa1baa6a2cd5b04a635bc6a28d3103ea294410f835319321bac01583cf1abe35dc6b482871732205440481bc9aef1c447f64d459ab6094c2c28583042a29441008c990b5a0cf41b84d3d89fe13f42fd915a9a67198c3744d25809203a4035452d8a5614b265fc8190fea02da128c2411d15093e65f82511cca093c73b425184ca09447964cbf9cfe3ccc1268f50992f325c12a825d04863baa64bcc971caa08fc7364c97848a095c725436584aa097469140d58036) (ReplayFast.packedGroup 6 0x14dc2c187c5009e076c090803107de06f4404883104564e6419485850a7229449af8189045a078e5ab83a115d104862e584ff09f60484528829306ca0cea090c4fb03c607845e2835706a629f45e1812108010a4e1168b46809f013c01781af0062079c1f781bd101220c402385350a6e18ac1498d491a72350c14583cf25290a4e14181db805e079c0d7803107de06f44048831037e09ac11581bf2732076a115c6f10e360ba417583cf0455076e112803504d619a40da84fd09fe17940df802f035e00c40f383ef037a20244188a511f621a3c11686a70fa22d2c1e68ffe809f09ac0df802f035e00c40f383ef037a203442688072006011c112803509ee13ec31685c70c420bd425482930efe1e3c1938361045a100c1bf8da1191634e4145927f03b60cbc1968b55169e013c2a6888085271c5c2fd85830a6e136419382930f9d136627f84fb0e8d12a613585fb037e13fc27d8365044a00d413585c70c4206fc38b802f035e00c40f383ef037a203442688072006011c2c18537064e087c1a983610f8a1f443bf840306fe368464e849f1a710dfe1e7837e8807363c0ba8cf4880333cc1e78cf485eb1c5c2fd86690b0614dc52886ad0f1e0c9c1a982930fa909ae01781af0062079c1f781bd10221f8402385810ae609dc528826b0bde1004201848d09522ec432682f4895311ac5cc81751b25100e27d85ff05ea118c23484d91b2e05d467c42f58be613fc27d8fe10d1219743bf874705e9100637a83d599fe05d46d0426b8bde00bc0f381af04ee294401883ef037a202441888110fc2011c11280351b7e09ac1ea83530dd509ae071826b05d60a3467f43d587aa36fc2f98a5109f636846cc8cdb0cba26d47e28fe11b261074231840121fa173492b822084d7038c1758175051a36820dfc1bf1b4e05d468141bf805e06bc01881e707de011c11280350b7a06fc1358d030952100c1c086ea895309ac33481bd101e21842548dcf07121ac435684630c0a23046dd44a98f3243e2201c26b1b9a340c0de880f10c213ec2018dc10e4a3f1420e84a925fa26746dd8dcf0a060d5c0cc8a70895313fc27d84630d3211fc34e87471b7623046e744038c8e171a0dfc1e7008e0fbc01781af006206f440887e1101220c42de8dc7095236fc2f984fb1b8237347e2865d136a10747f08dbb08c6100420190fd0b96002c11081bf194916f60f3802f070e29420edc28703b513662ff8eca895313ec6e68dc70be61bd432e89b50d0e36ec23184690bfe3b2c6de43ef835e19021b2c78f0e8d0a4e1b087c483cf06bc0178047044a00d411e825506ca2e446728d270cd2079c2fd85c707de346c149864709510fbe2e386211a0a13ec91d8c91093e205441c830506321362149c5c70bf619a41f3829307de12a630a86ac87df160429a85730e3219142548d1d090e2ddc5b984bd16d9079e1128035035e0d94334804704aa349c6728b91047a00bc0da858109fe13f429a85370ae6347c37b83ef0b7a17e42f287950c56121c15d81e719a2038c1468b5309d627d22fcc255035e089401a8047005e08f41b28b9107de16f468d8d271a3e1bdc67284fb0c0634ac2818b850d3202ac5ba41e78b7a346c6938d1f0dee19a40da85830b0213fc27e84fb0a6a14dc15d82a3096233443e281e70bca180c6958503170a2dec249883b1a39079e29c82bb0b0a0a8c0c48d1719a219a42e581e70bf2124c68e83890d5a20ee38d8d2c8f2b19a435986158f2a34b22dec6691a4e06d42c285830b0213fc27e85350a6e14e430285e50c560aec2588cd1051a16f40f382a30f8a345c0c485f90926347423f83890d6517e65ac8b8107422bca2dec2bb19a213ec2de8b4d23e2124c23f8d1c87df09540d78d1f044a00d41b2866919ca2e4411e8031008e06d42c284ff09fa14d429b853906be34441ab8353063234ac43683ef0c0a17943158f1f06ba062446543ef9a36140c1f7883f1a410fbe43080ab07dd17be30a8d9c864305d46d142f59b42370c3c08dca85cb038c2be422984ba36720dcccfd1b8a140c6db41af862a20ea017c047044a00d429a853703e606bc01781fb0bde08a430982690c56337c44181b8845317bc190802f03f607d4112803509f600c46728229192248ec68d85f91a260c1418c826b1a2234ac17a85031a5a0b9438b8bb68bf300bc0fa817519c917be190802f03f607d402384fb0bde33941148d271922348c91d8d1b0be211ac4da88a910ba2304695831910e117be2f78321005e07f40238307063a17e40ba8cfa910705d464745f992d217e430ac17519f917e60d5817519fe33dc6788d010c3219741ef85f1136a1cac45245ef805e07f40d58047062a33cc6ce8da11b320c1c18e865d0c3225a46c58da31b261cac2f7850307be220c430889a8643096412e832106ca0c546ce432185ae096411e802f03f607d40f98225006a13ec0dc803119ca08a46488b91060a0c646888d2b24760bd62fd86690b0213ec2b98d1b05264d04281877f13ba1acc6c886ac8373481417a402f835e00bc0dc8259062a34e20dcc02f035e160427d85730bf206e489587f912d2122c6a1843b040e32520dcc1af0bf2351c01781b919ce011c6a48d3f0be211ac4da88a910ba23040ba83208bf300bc0d78ce7008e089401a85350a6e184c3158d510e2e26dc1c48614805f))) (q (q (ReplayFast.packedGroup 6 0x146c4da8edb18ea315463b876710ee30143a680bb17c20e7c3d688e720be4e2464c4c558f964ea228dc463107e31cc231883f070232dc8328539075205946388ad10a3632f466787cf0b521dcc6cf836f08b63154811830b2185333e1c08877180a0ea40b2818515a23f64320899b05e60ab45f08353170618dc9654cbd90ee30148468c7706a62e0c99388c510864e240cb8be11e52277265bc463107e26d205dc0bb234d1d3e16b8b8286770cec3a74c9986a62e0a439c1cf10e5325e0d081911639260627586a11b0a48ec39340bb89d6031408640a188ba05a405d80a0907f20fc64b819119322602659c68d269d32660d09391163926064c081a110ee2c724c0c1a10f162fcc5e78b1d187605943a58c99028626044bf8597033e06044ee80bf0172031c0128c2b025a4dc48658c1499332ecc61f473985861ce264bc355107d3256258808a886318e42184c9189ce4b921a3c2fb0ef20d1a647c6c3220d308e36192f095ab0c44137483f907e21dc4ce483f907e2afa569c221062a338a41fc19b107d248e2a08186907f20fc6114921870e08b47ec483f8702165c4918a95124226740cf8165075227741a9919d10f2256c9c28a5f158e20fc56984c307de433456a4c8b95062b1c56986bd15ae0db4937483fa61e2bfc41f803b0f35322629c818698b7066c611c1a1154d024e0498fd8965f22cc56b4abf9912308c62d8191165e41ec55f4c898342316a62acf29234d19763bc81650b760f04889865d1f791e560418794957f066c55f4569a23e15a48904bf789ca1dda5e2c0c7142d2ede1de86d923b12ec664681c111792e6606384e5095a22f42c492c897231dcc82e8b858af20dca5c0c74b231d27264e48b8104a609547474b81a4263d524e4cf071df6096472b438f86aa0e364e4838d071e1a7c13949c9870a27225bdcdad2502041a5a6c1fd09af0a1480884d693cb012c30b91b293930e344e487fb13ca2d32297c52f0a6218aa5bac77306e527261a989c891830f9446049c98f9a45f40e9803b13920c743ce870f02212dce7988e7d049a3d3a5accf4b1cf2093479749c98f9a45f40e9803b001627241ee91af020d27263e689c922fa074c01d8fe313ca0d943e6838d01ba2db479b8e8316b209347a54b5d8486096479d4b59849a381c7a98f0f1e9e10a414849c993922d745ac4b6d96da3d0c12c8e7296db090c1208e9096bb337c0884b59871a27943fd836513924c025aac0b70fea20d2362c5c10d892d3e94e8b4f25c63d5a5a7d0cf04823bf25a6c35306cb0d9436949c98f9a1c643ce84ed071a091418e87cd0f3a45bc1a989c914a2188418f879a871b1f345a7838d10c61e7418e8b4d16a92d3e1c28b4e96af0bfc80e4b5584c21b4a4e7c9cf04752d3e3e683dd169a1a2c9a5809b021a13b41a9934b002a003404d808f020d2d3634f87cd071e1e745a5c31d10e52d1e0c58b3695d31c8c30d872691830f8c460808a94e329c490a825304b23962538ce911e1209547ab453d8db2022c29e40459be60112536c69f23c11d863b08a6d1d1e090c7a04a6d84b209047384a4d949a07f40fd8dde949b37541038e5e84a3376472d81ff1cf9093e1278d75196e09346ab424f849e357412c8cb2849f090c1208cbc848b093c1228a4d04860942526c2451e7a0964736424584b609741228e66948b29840c58af693cb0e944f249f589f62fda4f2c7cd20fd277e4ce89b5966e062c568499d83360644522494b83224882460c4e5095522960c58ade9137065c5174883a4462c42065c0cb1f95098e64b826290e3169c28b486d847e095473942499dfa3cdc1248e828d1f198c385904684c71a3c43682631dcd21b6726824b1cc906b604b81ad144d218672c8efd04863bb242fc10101d238da426c3ab0ca640043a9914a907f00e41a98159002e023a41dc6010ca51b863708753244920e60b28370902316a442f41e396ba078c5a3480d86aa0d4c04847e186021cba3ccc4e90d5212223cac56121591dde063810c8eeb1de41ba473985ba0b545a9468f992e3bdc79982491cfd1a2611d867302d21632343c19915b5197629b915e8c9b0b241eb46458e72066c5d246418782252a31ec2ad00a2129408280d88c531bcc69746158be200cc1f540d9813603622fec0690c524a622fcc5ed040a3eaa2e3c7e9175516f62e58cd8852307fc14884f68aab064458b454f8342315227bc02725bd13662d288c889531694863448b8b52121a201c08b0dd2472c37244019fe20baa1f7c5550a3615242a78ada87ab0a9408342f585ea29121e7c7750eee40548e7432d865a291a1bfc19b03162ce21b2c66514d90d7e0cd91b486771dd43bb86cf239d0cbe0c5832d832206344ef42f583222b42149c19713e109ae350848a845719f4620422583222c8a0f3c143028a3fd206ac3e3011616d406a86d50961076e2ff85fd204d06fe0c88a4c837b067c4f241af809a185c142863c819f063c0674121a10a0572067c1a11675013e30391d0808f0ef4067402f844a00d4017835d008d00c61ab88ca805f011c01781af0062079c1f781bd100e20041128035070e0e041af86eb06320f4c67a8d8d1a4236c2023c1bf035e089401a826b008e0d8427f84fb064e180c1b24047808e05c46c74047808e013c14583d4809f089401a802f035e079c0df826b008e) (ReplayFast.packedGroup 6 0x334467f838b03422e944658877133641e454b8f29078219047ec86b7026e1d2c54291c705e6088c1688395015e0cd414e882d108d33fe66889250de20f3467ec7d72752232a67dc3cd06b533e609985a5258d24961e681a1174a232c62d8925124e2b7c43b83c11613256c4cd93a90e2a47b41ad4af587820d1a1ccc37b019e22bc5848af507320b2486e90ea95df4c9c57789b099ef438489b4cf5a1c2238a678c2d126360e6486e451f896e147a5dbc0d3176d18a62f38628835b092c0d648af915e033a3f0c54d1bf914f61f1853c86eb1de41ba45f9805617e230ac46b0c291dee3bd87e0961b1c3458649c78b3a271a4e2c05b235d21ce2f689c48af7157c439409d8af60272675cdb51b6533a643e910a921f0c544874ce78b364bea672c2852699163e2ad858e992b06cc9c245db8bb61e72635c06326d10c8e3ff8323205d319e0718dea98bf1bf47c84c3b85fe420215bc0c5056e4dba5dec1330dd9130636184c0977713ac7f44b058abe04c484e812106164202090c1431742048229ec5d10bc214f20e1cf491e220c6418a8305062e075c7ad8ef11e8a3b3469081bb03851b761f183e519290f3e1e786dc94571f545de49bb8c9a29823d9c4eb09da13945608ab50f662b22491c0c725ad09ae275826a877708b41dd4873825e1bb240bc2a70ddd053627d814c8fbf0ef4069892309551d8e3618c668d9f05941de935d008d1a5682b8c3a87ef0fdc28a442f87ce10ba343ca9917ce075c5c346758956022a1fac3f50a290ade0d981b5056d033e0d080ce872f15e42c58b0487231dcc0b2883d178a022c43940cf8ec6033c672867517d20e641cb837b19021dcc1bc8bbb137626f41bb86cf079a37fc604874d03322b6c50b8bc510e602bc63587d518f60e443ef8c5e8ceb0e5c1bd8c8106f22eec7e080ce872f19d40d0819d1456033c3438ce518120e5c3a69391178a1a545f4881718d51a569c88be906ae1a52672c6cf0342320a671c56123b521ce3c5816502862e840a288730049336e8e681cf24b133663618b348fbb13143ee439b87320e6c5854cd7872e0e6c5884cd587320e5c5e3453d8a7a0f948b6808a85c30b841678b5097331adc5cc8ac88f5f0e64361892d26b21eba668c1a115bd333e1bc837b14f125961e6896483a30ef49828387036e074265ec3d7102f205c4964cb7833a282a62dc19903422b624b2cf2912c901ee0838fc700f601cc876920095f705941de918492d7034c5ef43c387864c0a15ec399072e29f20e8c22d02ca03141de82b706e20af40e886251f9d1b3e36780ce8ec7067451543fd8b523ecc1fe84848d9f2ecc34346958c9a2bea186c30d04c519d61a6868687230e448db456f8d4e1a5206ac3c707221db406a91a30d3e45f42ba896b0d9e19d490b43c78e7a37c21ddc56f250d0d1e1a38c5b0ec5052e1e382fb02964c2c1dd47e3a22631e43a98fd4868f1de43f1414b82960d1c84a4c99a1424eaa64bc23b001a074a638c0c723ae41323e0c3c90f82034c63847558eaa0f1c3e14c7398e64152597cb6d1ead1f0e3e18b2f0f89322e1c38fd898f30f047de4c75a22631ce1e08c718a86061a1bac3c102ca0dd2343c1a10d0d25ae4b5883c98cf02c499440d587ca035262dc6d5011530ee371808b202930e62c28180980b15e40c04be5879a19125f1c0c71f412f860638fcc976b18e438344a78b56129a24bc6bd092d2d1e3bc8b0b16020efc93c40d1a2a20344012467590ae08d433a4ad58f8e4ea23f1c3890fc5060e0c180bb1872068463844c1816213020c1c0bb030630ec0d08c7283072b540d08ad523122b545a38be105a2063c59b8a830176285c5d980c70faa0db40c18f7480c302fc0304b4795aa2a0c5a38bb497bf050c9b64bb583424e4459b4b47831e2b52597c76d0fad2b5605d8b2f187e30dc41f855323ee221c7168ad503222f3c58e8fb710ee2fca56aca8327222b52597ca83017630dc5d98c9695af0f048e34ad58176325c61b4ad18176325a563c221062a335254ac0d31f85126e38288b5116e21ac7098fd1093516c62d8874b0c6a12fc83a840d118a450443591e8950702ec62d80bb186e06645684a5f8ac2020c97c499d8c6e463a3a7cad51f7519763408a7881770d5405d438d89ca4a3a17ac637170107a67418e3901de3a920c1c1e90306319c35d8bde83d32f9463c41838d861ae45f140bb83060e345978ad101762afc17a887703d22a5217ac2f5071b066c05d8abf030626741c689dd014e1f3432e83a9116631dc3a78be114be30141cf8e9894bf060c6ff865c8e9f27743e68fc1176a0d4c3a78e82933b066c4ce4a078e9a281a4efd25509e126760c1865d01762afc63891a7116631dc1d48165233a471c43b887917c231cc0578c0518ca0e7c903465d933a2d1a0c1cc9913be02ec2d58abf18ea32dc54a81830cba2b5c0f4c74d197a2a0c5038ac7033e21e44ee4183952a0e041d48165017632f40cf91c70306277405f80c70a720d4c0f4932f1916297a65ec165233a483265bc19b18e9323e38d82768cbb1f2c32e4c75996e2f845688c99180a04f463a838113be0ea40b280bb0b5631cc0cb91c70306277429c8353018e2e0c632932f18ee234c4248c8e996f277c5688165233a469a64cc87713bd26d62c3858906dd146e05592e681770d54231883f15a2)) (q (ReplayFast.packedGroup 6 0x8b459b854d0b3a4aa466d816916721f54171863711aa3cdc75a816f21a247fc8ee91230ed61da430788290e6e22720b4c22d0ee61e9c1e68168822f033c06a804500f2070c08b819d13e241dc59b854d15de2ce413c894512821d243d383cd071206ec58082d507ae33d442888530e6e1ccc4218e2d110a388c9b3913721921dac3088b2910fe2274041881510824bac70341bb8ee60e24116816994da0c1c18e839706e5045e067804500f2070c1e68b3d1ff227b447388ed110a215489b89b1165242dc59c40d583860d340e18357008a01e40e180d520ee033c1cd8b0b16222bdc59b854d02ba2ce416487a7079a0f2c0ce811713e105763a4917321064c9a08bcb0b16222bdc0eb8f11191a36b45d88cd91eb103560228b0b16222bdc0eb80790f4e0f341e5839b03862cf43e983990abe33aa03cc18f00f20dec0ce8045038627c459e9077069a0d5c0678b3f06f62cf41bc8b0101aa2ce459b854d16220f1c1bb8af705c64c9c31b88cd1176045c370914f045a1d1416e874e822f2bdc067854d167e0dec59e83791602035459c8b11264e233440e88c70c862314421863705c61d2c2ce894116160e540eb816f0662082c10485090a0e1cac01685f7038a06ec08b40d58f8e42ec06a40798722063c0e18357008a2bdc06781c300f241dc59b854d167e06744f8816904f22c443b6894712860efc37083c702ba0e2414f8637264e231c466882b117607ac16e90d9226a0dc42d48223166207445a342dd928e250c33b8fb30e122cc426384b9165212bc59a41eb87120c2c458874082d3070c1ab80cf008a070c83b8b370a9a2c44585839515ee0b240eb8aef16721f1c0f583891e1d01e61c8818f00f1057637083bf15ee0b7417186d7167101e6022819d13e22cfc1c583cd0eca150c29881c30f161de41df80cf008a2c443a58b3d128e250c1828b372306046c0ae807902d10c163c58779077e04c4915815d02d342140388169046e33a4182877487170e2c1c8c34d03850e2e1c5818f008a070c58582c907210e2e0c78045167a01145888b0b038601140ce89f107160e461ab8af68717070c02280cf0e960e541eb8853110a45dc59b81310abe214442181d7226e0ce4594813721a50b7657b83bb05aa2c02167c08326210b0e2818182853f2cfc85d8b38808b0684022429d87161a7c7dd404583864e4416781c3008a21dc66a8379047a033c3d3814302ca1e2c14f8ba1178a05cc0a2829d12c62f1c012812d06ae258496d8b5119ee2f6a14ec35705861d241eb829d10a62df460189af110a44dc0128c57054304b44b0429f996e0d5c2168cd506f2033c0a183d710a238b4875819d141e28b44fd838903ae3c3c6d690e6853b0b0c65e4045859e070c1a6804482e7022c06388c1134901160ce814302ca1e2c02288f5172a258c50583871742285c0a28357004a2d446d6812d039e1e6a022c357142e02bc66a819d019e0f3402282a114a21ebc66788510c9901160b98a171b5a2f140458165028a050c5d0878b0f4e0f341c3829d053e41dc3b98391107a1f540129085025a432c022429f86f61e9c1e687d318162e2c0eb81711cc50a761c38173142e36b406787490f4e0f34678829d07221a1c3ea8f1c853b033c0b98a17015e2f140458cd5033a1ebc428864d05ba2e2c4578b8282e70d5c067819d141e28141c3890311fe1e2c66a874902860a744fd81d721ce02bc6d690df06f605cc0b78a2d20ee27742a691230e661cdc14f931b120228a214fc1d70e92239c474888520be20b48648117053e18c43ed86bf0b9124065028a2d0d3e1bc44808903120a23fc3a4814326ce24b435f86c1144a225c06888a9025a1a1476147af90d638b43d790eb18da2f14516404782ca011a167c1c327220b3a3d9c6a11af50b3e0d082cf0f66070a092c03702491ece3d983cd17662f145f68c6f0586249463f87d506da1af47ba492586ae2ecc3d98bc518de270c4e08165028a050c5d080cf171a1e2c8428025245604b463b90cb0b3a3164170930f26f91ece0ce8bb3145d10b616182db14150b3e16781c285c3153431d83e9096a10b216ec55f028604c40ae90cb24562e844aa8ce1160a42042d2830b060a0c1c791915304ed0b461829080859f06740d081431766439c43b8bbf1382270c51780bf01721e2c1c38025025a0d5c0e78b8d1b5a1e6a15ec5a5213901161c48c07039e011214ec2e114160b3c16489fa83870f3446589650385099e3b389ee838721dc14e81a106f2070c15e80cf0e922f945428cf105862b641eb88511c5a24920e1c8770385074605581d0838706840e141d18d02099a0e1c29d03862b7c4b280cf152e1d2c1e0816505ba0de40e88a85072a0f5c428884320f2266c8e381371a160cd4179877483870a741bc81a1079a2b7c56c8c990ef20f0454b8165150a47bc161839503850a7685281d18342033c4dd81d12626291a0e8c9bb053a1ecc06789270de21d243d383cd03a22a1498d82d10d76239c4429075156a28ac271877693770f345d247b3879a06845d288cb18b621dc3d9838b0d3e4aec67d49258e924d9c4968b988f673ca45428877152e0a7415e80cf0f4e0f343e98add0b460dec3b390eb0f66239447687771c2621545648eb313760e1c3618677038e3e64574826f046a1bba423c4370ca10a7649280cf079a) (ReplayFast.packedGroup 6 0x3c247cb8f5704ae011413b86ea812f3e5c04680970de2084c7ab86fd107a3e42109c0970de23d0c7cb808d1e12092c7ab826f0dfe1bf47c58f91042a294410087571c39025e0468097041a025c0f989551f2e3d0c022808d1e12092c2f98f57042e084c7cc421785020ba4419882f1fbe3fac2944213842607cc70e82e5069e0be475c415b90663f7c84c40979f2e3d0c10b8f571d7a09cc04b415780aa055c1a8815b0c4d025e32f8fe314a23e142f88e91012e1ad42358033059622aa10bc9551f2e3d0c0468f0904963d5c1378a510402080c70e8f91042e0f724aac0451d7a09cc37549418c4a0a9c19547af833e286a102c7af1dde381c1028f4e8cdf0acc0ec810b09ca19ba404c02d004e3a123bac3a5091d197677283a507b9179e3ba83dc8ab308442ac45078c4a06b60ec832a811b02340f98f971e3a01147ab81ad1d2209744a08f910bce1bf42838eb90cba20224a0cf971eae3a440f989411d72086c404cf971eae3a4412e80451e1209dc5138d0b10123e6441886f5050e0ba24a0c25d008a07cc142901f10663f7c513892c835b3d5c0228f1d1f2e02340f98f431d7a09ec32f8e91012e42c40d692491fd63c24079882f1c3a0ba410e8c5e8cbb08640228dab1b4e3874079802705e22794419841d267e10ac3ec87f91fde3e2c2b885a508ee1972172cf57008a3e5c7a18ebd0cbe0b92496c21b1e11240e1d489ea915f404424f48a3914640623ded0590f7920560cd89d48c7b025406f9331015a107423184f48b1f186c2528fd48887067c5d24423808a2822175c04517a5023678e808d1f223a444818f5703fa0bac7cb42c3a6d6215c939408d9e3a023416142e581d2496a161cf971eae0b0c32c82e51c3a1d5c21e8f8b1f0a1bfc232848916f10b9632c841d1f2e3d5c4a282c314a20114172885d1f321bd440a42e580963d5c7cb8f0904de00ac4b68807101e400c3f5849f00d634947cc81011d72186c1dd8f8a858707d40fd8f091c3a0c7418d8ed71f36196421e84431f0a1454161408d8de23d5c7cb808d1f221c9c38f861703fa108c748825d14a209cc31e82e51d71141e1428ffb14e9108e7ab808d1f2207f47cb85e70e4e1bc470e85070846037492284eb1fde3e1499f892c88471bc40468f910e4e3d5c0fe8e1d009612cc7cb85e71b4a36a40228e9101e6009c12e89ff13f6279417885970aa6108c41985af0fb21fa444390e30b1e01a230acb131f09141e7cb8f5705d73c2412b8946811b3d5c7cb80451282251452886151c3a023430d87131c9e3e2c7c2846505d63ae44a38507115e36140418b770336296a457cf971eae25144a3803b256e0d54457494784ee2942046cf971eae251452886f1008a1c8c7cc844119ca3ae4046803b04ed18564a286f1009620547cc87131f16040417888331fbe25b478485070c2a3a424a2c25d1d2125067ab81f507173c2418d838a925b00b44f24927833e287a492c5791605240e18d816d1dad188e339836d0656342c31149018aee446247fc579227906260a1818891db1a0c18248d5808a2d9a460c045188122c60228bd0915f01145b2819f13f107660ec8ee48c47188c255405f88b2017a44ec89d1f0210ac70a489d884a109c70c487f85560f3a047c015001a023a254cfef09521fe242ec601200121562dd937a90a743b40c4485183b2123a40bc2b507b9141e30d85068cdf19bc3128816909700bc65d48419082376c0718de6908303a40798e34907b086c415c6012015156630085589053368c6c9850319e5205624f82871ff51f1e15183dc8f5f1ebc6fa82071e051ebe10182011c311dd615189aa8ce3495c3ba81650ce11dd615293088ed706d47e74615883a21743f4861517563e1421c8f8a8ed3012407580b68ecb10f432c408d80a20232175c6ff01de0a142be82eb2012490a3a7c15924211d1610d86588e570ac4201465d85061972343d347093e18a42f88f1d1f223e14310821108724cda32ec3631ef9195e10a8f1c8c9b11ac7c284391fdd18c638084d68a5314a40018faa8b9338747c2933f0b9117de38791248b9300b42f58d2523624a221a0c3410a8915a604a8a75009a32fa046c1050119156631086568a1308f42fc45078c02195a20fcf9704ee11ac20f44af88d211ac7c5843b1f0910b63108b92883f3fbc7c243d797ea2f440eb8b64878f4d8c4ee43bb894a450a1cdcc25186e0fa460b4399a0063fca1cbd33f1f210de61d983dc845708ac622432d865a31f432e8c60845708ac612432d86f22ee433e8bae85270a4c196439590962c621c8caa70e6a2ab21c5ced702da3a421bdc45b269626d21bcc67f0d063172198c039261d0c160558e8a85c73f6c58c429383160a4a16ec87711950b2653787b0853f082458f429d87b63a2a111c045014a02ac5094209988607ae0bb841e83a3074435d86b91799074661786c317a50716386827683870ea44ad41bb845a03620cec4bf0ab21d340ce40d381a6471a0cec6b9081a15a2068c0d1025243920ccc6c3097602c4843418f8762465406991e482d30e7c08bc5a31bd901160cc804481ab071c11040cf8e86169c573829d0fa901160d0804480f316a49134045831e070c1ab81c3069a033c0228af701aa09e44a38943128a250403c87490f4e070c1e68cd71622045c1bb837b06f22cf458090770f16))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1241038045011a198c31281ad056219d47a180990c9a3d5c022808d08063a4403c84910cdd095e00182e91eae38742e38f9101fa3d5c046834f1f321bdc10380450c22095c14086539e8617ce78f85f3047a128c784425797ce0d6412b46119eae081c0228279054a0bbc419820d1fbe3c245a785f8869f0d3c17c42e99eae38742e38f91040e000c0228eb901d2194c7cc86110dee172414682ef106620bc44f889505d23e2c21584930d8a4a22174cf5701d2081c022828d0dee0bbc4198fdf011a181423f82e90a1319a491386af0a123c22174c20d05d1194e7ab8e1d1d72171c001808d0cc6194c33ac62504f20a2433a86e68ca7189404686631eae03a40248f91040e011432986e90dce124432a88511d2208f435ac0950cdf2d5480f46559eae01147a18099016e1fcc4178b6d05cd194e7ab8f91040e0114153820d0c9b2d3c78490530bf1171e04685fb0006188432983b3842a000a174cf57008a3d0c5a792768007000c3788f1d1c3a01147ab81fb05d23e64143849f200620bc07e82ee85d33c7470e80031eae0ba47c881fb0de2012c022808d0e1e3e2c080842b09ae3ae432685c685d307ec022808d0e161c647cc86871f15000e78e8e1d1eae000c7cc82870c323d5c0fd804b008a1c8c03cc08d165e29c44db807905d1000e78e80030caa38747ab81fb009601141d98f910c2e19343378f8b02021ad2337c1fb00960114337872383ba1c7e0798e908cdf09e4141867526d5077680d81dc87673d5c0fd804b008a02342fd83b3204a3e2c20e81010cbe0b0c3f5883505ce09e4426868e8cab38747ab81fb008a023475c80e9050a1c7c7c885fb0cde3e6424f86871032400c7c587eb105e12541738655047a16f496a848105d229c238fcf57050a387407481fb008a29d440c90030fd620bc17386ff847a38747488a7126623f8c99f466f9dea02321f5c41d050a03a40fd8045011a10e424a8f850fca1f9c3f5802d2006216c41a932105ce16fc11e83eb08c6105a161cbab1d21000e00181f31c3a3c7402580451eae0b0c7c581010d0e3e6432f866f1f221ad6380842b0b8f0bc474885c710651a1e080828706f119be7ab8101011a205c347865f0cde0a0c33ac3ab1ef919be7ab81f30096011417388331fbe1f640ee85bf24a624b232fcf570c9b08f46858b6c858702340278f57000607cc78e8e1d008a19347c891f51d2203cc1618f99050e127c37b90108587023433184a501160b0c32ecf571d2203cc0228279055a15c4597901a8c9b3d5c04683b31f320a1c24f9003105e01147ab81f31d2203cc173821b14e10ece33184a50c36466437242bf88c611fc30a40039d7207cc78e8e1d008a02347ab804f01d20a1415f8f8b06f23e6433186311f22186c001868f0dd219447e188b3247d000e0228f1d03e63ae47ab8e1d01d20afc7c586311f220a141bc8f99011a013c00143798df222ba001c0e90cc60de430d86e50ca2124420e8fc30d5e08f41738833105e1fa43f98d2500061da215fceb91e3a3d5c1428e1d01d2023402781f3008a36ac6d3864d057e0ecc7cc849f1032400c3f5882f05ce08f424a92e125aa16f42d4824b0c51125620e84391a4a00b47c243b38cc61a3c30d86510dd23f0c271923f1416470c0c88902857f3ae4326862d1e3a3d5c1428e1d01d2023402781f3009601141a782bf0cc60de430d86510dca10747e184390d5e3e1411e802d24d20b9a15fceb91e3a3d5c14280e9009601146d28da91f320afc24f83b31032400c74887eb0fea20bc04a8959016e0bbc0cd86b9092a30348a08c828c9b3c747ab82851c3a03a40f9808d1f220884748862909ee489c23f933e8c530a140228f4316da228a157c2af07b9141e44e85068be709a478f43418b9617ca19fc33f0681189e0d28b5e8be7174c35943af8cd209a43038c96835b189415381ac856318949c382b1075d07660ec84c5096e304a2f8c62503661b8c39545ed841e041a2f3c04518911566371808b036a21fa294c03b02210d8e2dc83628807198c0d886070805141e7c38e1708523dfa25ad0db0e5e3ec2257c2190221128e2f6802b1159123e022898488830f8c1f28674812f17ec04b441f8cd206d442b9216849719a412543518946027a174c31d20b90b961b182be84df344c6b982551975092e3b98688842f212c6b942139c863a142818e8e83b3305c25a8c2c812f215c3de408d811a084c106808d012e084c0ec865d011a025c10981d9042e3ae41a4935e842f084c04b808d1f2e07647cc82171eae1bd4146824b05462f9c1aa825783362a1a125c08d012e084c1ee81d99eae0114125862505660a9c28381d91dca164475c88410cde28241449095250a3df2125cf57008a3e5c7cc86f5042e092c12b8bd305160a347be89c51d71095e748823d008a3e5c7ab8f990dea085c5b38279054a3ae407182ed106222644158f91040e18a470e8463095e107a125c0451f2e3d5c4a286ea842f3e5c7ab8f990dea011438f8723254e251475c828d1d22038c176883310621f6444c82171c3a1a1c231864c842f11042ac4213812e023410b8213049609dc1a7848e849709dc04680971e123e5c7ab8257042e084c7cc86f5042a1c7c3e38b9705160a347be8eb9074a229a10bcf091f2e3d5c12b8097011a251c1098f091eae080c2f38f908427) (ReplayFast.packedGroup 6 0x130c2d7888910d2384c174878516320b944884363870207aa1a7c38113d90afe1c082be85cb04c417242bf808a07ac58f414b87021de41a782bf0b6a052c46583c102ca4d74584414b8702052c46542bf869e0e0411e89ed15ae4ea44cd8d0b0e1a0afa1a7c38119f90d16398873519f202ea1a1c55d07ed0c3648e808b14862acc55e8aff23f10bc65208c1914850ba605584b908a611ca173c55d07e90b962d283f8857f0c341ba42b5877e479a158cc671bc50abe0228c4e852b0114619428f808a312a145c045164909ee875912f17f1095e0228976842b011458e4211808a2c5a0e8c045142106b65b4806d15d903e635e85b081db2c8c07c8b1c81c303b4070935a81db03f407680f71ba5056e2e691d2823b074478640ff9a16471a07ccce7161d032e8df80ca81eb1d2c5d440b7818a041a056c0ff1c1603e46ec40a381de03ec6e9409981ea38ca046c3c7143d01e65588aaf26c62a9a034c59b25b9013e2cd87350a9a204a024ce1d1eae03f40278f5700063874022804900d23c741598f9900f23e4410386f716cd01e6027806900f23c72034c049009e3d5c0018e1d008a07ec5b38b6500d23e4438086f71f163e64252865d06da06449d48aec80d3000c022804f1c3a3d5c0fd8049011a01a47c586871dea3e62034c08d008a27e45b28f57015a3e640c8828715da03145a44049809e3d5c0018e1d008a023475c804900d202647c8820716ce1bdc7cc8663035a18947a1815b04fe181c5a485f11d222db437284910d690266034804f00f30a3c04640699c3a3ae4024804f1eae011478e81fb050a01a47c88a750c2e20640ee87eb0dfd01a670e8f571e3a07ec027808d1dea095a027cf571c3a03f404c81f31eae3874022808d009e3e2c03c8f910e0201a42f98069009e3e2c7ab80791f221c040f98e1d008a08347848b4f094501a60468079009e3e2c7ab8003008a387404c81f31e3a08843438f990cbe1bac03482691e8501e610a808d009e3e2c04c81f31eae000c70e80451e3a012c3438f990cbe1bac0348f43055a01e434782831efa0f0408889ec80d3012c022827b05ce077441785c51fd642c4748404f81323d5c0018045011a013c8aa8f9900d23e4437b8c41143606440cd8b2115560314063814303a241e462640698132023402791551f323d5c0018dab1b4e17ec3108069054a413c051828b1efa0d141a18846814701145e88877052901a60278211000601149b0404f813207cc7ab8e1d011a3c74025804f1f22088430b80690136489c1348fad08c611fc13c861480d301147a1827b16da0772027ce1d1e3a012c0d5808d009e02640f98f57000601140568f990c320a1c24f81dd103208f43f580b70cd240a4357847f09021dcc7488a711f0a20243cf80a307be00240348325023a3b5a05bc21b169d02b6331861b094a1ba41dd82b508064d8204ccf57000638740228eb901d202b47c880991f161c040858a1a813302b47c88f571c3a3ae4074804903e6000c022808d016e3e6437b828d0b923104177860508fe20cc4178fdf0fe614247a18099032202d205bc0b7015a3e447ab8e1d1d7203a402481f3008a369c04682af12823f5c428849109423a4411e8269004e1ad4784828910e63df4407833d06c63f943f585c3090218f4998800b09c6454c99f42af8c4a02343318f5701d201240f98f4302b609fc303865509221b942f886e8816f02b47c88f571c3a3ae4074804903e601140468f1d009e0a1426b86310c2e1bdc7c581dd1f3208f415f9124815b3ae40f98f5700063874022808d0bf602dc7cc828d04ae08440ad8669015a3e2c37c849317a630bc1168e270d5d02b6784802b1eae03a402480451d2229c404a901f0d6a20cc41884910fd21fbc24a92970159095e7ab8eb91f320a3404685fb1c3a03a402480451b56369c78e83790c323e2c0ee823d0c5219a481486af0b5211e4172824a816f02dc32b415b9e123d5c07480451e862d3c13f925b05ce17040ad40b78c36023433185fb1eae387475c80e9009207cc6d58da7050a02dc2208257036a01e42f287f7082e176c3b785a91f6a1a247e185590dc9095e3148f56816f3d5c30d808d0bf638741f5865080f30114046823d04d207741738e911e1216fc8608832800738747ab800304020e2a001c257000601e41578eb880f3095c03c86f11eae000c70e8045011a03a41588f99051a0ba41778833105e3f7c3f487f3016e3e442e482c31e121bfc2fc42c384d23f8a05bc049011a1c647c58493016e025474842b181d201243788045011a1c3c3858f8b1f2210ac16187eb106a0bbc178828904fe08f47be87751e85095e7ab8e1d0e3e0d3c7cc800304ae07cc03c86f11eae3874022808d07663e441588652869f095c1a7800284af07cc03c86f11eae000c70e80451d7203a410a8f9104ae3e6414682ef10663f7c1068f0910e63a4212bceb91eae03a410a8f9103e61bc4022808d0e1e3e2c21582571e863a4499887eb106a0bbc1788289047a1dd47be42579d723d5c07482151f2202343878f8b085607cc378804504fe0bbc41987e91a4a00ac1068f0880f3000c12b82af04ae3d5c70e85c71f22081c0018045011a3ae407480791f321bdc2e4828d13fa0bbc30288331fbe0ba4284847f02151426284808c85d33d5c7a182b199a63a4203ccf5701d2)) (q (ReplayFast.packedGroup 6 0x5a610481691e52068a104c19f069205a41048f2913cd08262cb842106a63ca44e689e30c6e463c26184d11586276c54a89d682d3066c0b481a306922a6443c83a906a63254104416983360a54171816906920c5c2508ae30aa62a7c2cb83770b5e222c442932706a629a21bbc4c309962b3c8498ac4862f0ddc0cf89e30aa60d4c18b437788421aec2cb8377059a21e41a98a6514aa29742a9839f098638ba1bbc6bb00d221e41d481650ee60db41b78f53061205c40b78e4682d30d240b48a9f09422b8c3a5859710f22b3c1a984c3133a29a20b4c29506920b8c0348169084216ec2cb83a902ca1dcc1b8867313ea0fbc0cf86bb13a60e7c71784b309861344561862313b6136c4eb4317833e278c4e989cd05d30e7c0ae416985c61aec2dd806910f20ea40b28773238e0db41a98371015e36b433989f5017605a49a8926f14b90b8e5448a6b151a1d242cb835314a618dc8c784c310f22a02168c069257d0a6e0cd81bc852b01a43e78c6884130db45708a8714c62b2c361926e82d32a7c9a88a9280d30e2403440ed89ca4aba069d1f705c501a603482e901da034c0348169082d034e022806901a605a40ca40d381a6050c8bc80690702249c0348381055e1d242cb8bd701a60c5c5e28c1d26e20a520b4c35501a701140348381053501a602280d301da01a41c08c4681a7034c1c080690411034e1c08069089e03b43e980d302d22e92069c06907020114621848f04920ddc06982d1215230dc1c9936281a73ca41c0804500d20ddc0768c431552156c2d1844f0fa61d9c06988b110ee052c1cf912f21a223943168e131e6a1e246128677227d0c5635082bd89d623fa0c7c6d9031d09260228988829701145fa406981da01a40a58191070208460228b2682970e1c1c0814b008a1baa0a5c191008a01a41c0814b0f160ddc4f68b2311c22c8c2a98939126a1cc415e88f3163204c484e8319096e15d425984c5163608448b391c5068600920a5c14b00d30114124838100d203b476083811332265c18b8bc510ee0b4460f8c3518a230fc25e8bfb1c750926022838100d20eca105c2c103ae082a034c04501da0e1c1c086eb0fa601a40b4d0a9062a0d74124406987020b941c083870dd601a41bb82dd03363ca42828a8f155a29fc39881688a0b1d9c0cd8f2914fe2a3c1cf912f11ca23ac709888f1e6a48c45519237097a1414552406986ee01a41c082e5011b42a41c9819f011901a63b3859506ee0e04284831710ee42a45e283cf072609ec47288eb1c26223c2d783c700d2156660d84bd186114261bb82dd1e52066c1c8c391155a29fc0b48a8e8a0b031c5f0854121cd135e91c84c5154a2a8c06392468947066c4b8408d811a2872124c24910da2182250c19b033e279a24dd2b324722b1457f8aba835313b479040d38352034c174c38105d1034e0d480ed01a60e040228c4681a706a40698381041312540228208892b011458f44739622062c54b43c38786099a227c045171d0f0e49888d681a706a41c088c1008a0e1c0b286eb04ce235c71680d317ea0f0c6218bd10d76441a069c26711ae38b402287671f6e44bc9cf8bd10726034c616428fa6ae2a120d4c28f070206a40c8828a851f03b41c081a9051e105e0228c52851f0e040d4828f008a0e040d48417124e264c4ca82d1142e2f14057844e882f0e040d48416889f30f49a88c32882f011414d440383362b921fcc04515550fde8318a40835306a41a6834905b90ece076819b156106a602281a8875b064490f42e395460ecc55041a9870206a4076927d044a346417181eb161d0b8e2a987670b2a0ddc1c386eb0cfe3acc46b88df03d627b4716888f220a44447db91f70d6e2c6c1718b0683530e0407685950336100c1fb83ad0ece2a3c5fc87490aa60fe40d444038b2a179c6268aab0e92154c3b387af07f342a45e2831707260ae46e843ad833603b42ca837707ee1d9c1c386eb0cfe3acc46b88df1c5a223c9cf8fb7225e0e4c1fc85530b5e47dc26a90a9075a27521fccaad186225ac5ea43f78b2a0ddc55883870dd619fc0cf8a212722285c5e2831717b202bc15c8c35023a0b1c24d43f59da23d842818f7087d70b1c16c8b48879f15249554375836e06d41ba43c7a57220fa15bc5790a660ada1d6caa309a2130c1d68aa08767067c2d789d509860eb68378aa48717066c6874379833606fa1a7c55d069d0d8e89b863b00ca233440e820a869f02141d6864f089e0352191c4d10c6a463a18bc317219503b602280ec85a3157c09882d102410ba60228c4485cb110c40a40ed81da0e045c741a9833e2832076c04501da0e0462281a917660a6a0d4c0ed070206a215fcbfd097a2ffa15ac4d3099a30420a5c381119503b61c08045029603b415a8bb316450ad60228381253603b60a58bb301da0e040a5834d0b4601141bb82bf0aa60d3c1748b0f064613ac15e88e3118e190c70982e5056a085215ec731057a2442191c04516320c6426290b704210c6634180ab0b4616bc44488691c26159c79a42e983220afa172c54d0e6a2e7428242b58262157c18c903281db052c5d983810fae08f40a5834d0b4601141bb82bf056a07ac5908b070cfe0b1c413821101da0c8c3588f7281db011407642b5857e154c1c087d70296168c0228377056a0efc0458363164224d458d867f079e) (ReplayFast.packedGroup 6 0x5143c58024811b01cc9c8808c837b4e44039408d853601cc2cb8045012602346288a2105fe21dc091cc3517f6018460f84bd0379023614d8073008a0abc046829b00e60114091827b00c2287a13dc29b00e6011413d88e50c86384c1864123853621dc091430d8ece0a6c039804506190abe14d8073008a0abc046cbc5143e0a6c0228073178a28744ee829b00e6011404690a902de0e4c6f442af8536165c0228347055e2f5c60e937518650d1e022829b00e61d9c13d88eb068e223c60a83c7246d09ee8548877072609ea1a3c04511ca23ac3218e13111e34dc83e8558861b41f40308a1c85ff2f1451042e5898a48da091c045179e01145f9883f140e30aa08fc11f024506f61ab918f0c762daa093c083261d018604190cb0ac2050c5d08357025a049c1a681bd004a40e403042dda0e2134431c8edc853741ec03941c582e23aba0dec5bb1b5a30e402e40cf82de05c472440cb89c2112205bc4fb09b101ce0cd807280f30f8487683ff0db501ce05b804505ca02dc0228aad0aa6246448b816500f201a42cb81c50ee637fc7e08a8f0e96033c1e086411fb20d1c8f782ff04662aac065888b110a4c9c52b931d00e62a8c56984cb2671033e05b8045155a07146ff8a8f00f23f0453f80cf15620c340de41c5816e011448c891700f20a6c1e0806912b64ea44cd81cf038a1f5a14dc0b7008a2abc5588359016e011455687490ece154c03c859705360b7453f8a8f073e43ac6e888eb0966223c06583f909ae1ddc5508aa5096e2a8c1f88d8486b302dc5418045155a0a6c16e8a7f151e0e441cf816f1bd1034e9768326819741c4069407980f201a407f409382e623f203cc0b70536066c02280b7155a2ac403c8045016e29fc0658a8f01260c3605b804502ca0b941868aa3140e2fdc552430d873e1d242a980690b521a742cf9135154a1cc436192cd0f6101e602280b7156229fc0658a8f073e2ab43758aaf00f20df408b82e50e621412065c3b9019501e602286eb155e0df45588aad00f20d641c84093816e0a6c04942fb8af24182049c09300d20bec07fc3c101fd0bee6ff80b70faa2b9c17d4093816e01a43eb8093016e0114375819b06190d661c980ca861b01145558a7f155a2abc55886bb07850bee0cd81bd8b2e01145558a7f151e2ac45538fb70e9a1aec1cf854903790a6e0228f2905c906f64758e2f111e134406940cb82ca01a41d9909505f645aa05bc353016e01a41ac80cb0f9a2d2c6a940cb833602dc1ac80cb037a4e741c383b100d20c348d240cb816e0a6c0659345071e1282065c29b016e032c0cd8c5515c90a6e1ac80b700d20a6c3e6869f1aa60ea41858bc0837b032c0de429b86be032c14d435f8f4e02dc06580690b2e0e3c1a48173075221f443c819b12b62b34545842103524dc455c4359816e0d6479480cb00d20a6c3e691a486b30d6406580b700d205941d4844108061f341af4359819602dc1ac8a79071e128a1acc0b700d20d643e6816507520d7e3b9836f06e20c2c3ce897d1f590d661a480cb075232540cd8a9d1516299c1a1c2c10633075c1cf8f1081970d4c1a180690196063e1168b151cb9032e0cd80b70686458c0b2919d094202dc1a18165233a0ea41a4835f0aa601a41c3887d033e0d6443a9065031e032c05d853313b604cc37689d9096e0c621a1c19b068511063e58092868702dc62a8353088202dc0348597069211741a18a9f14d212842a983a910fa21e44ad8acf0936222c442913703522aea1a1c441069211748c687670692067c832813710ea02ec1a189d11346274c1cf88d310921eb21a1d0650a6601a41d48349192a21f443c895b177a04cc284851106860c743cd4343868614547f7879a8a23294c52d8a0714b9142653e8a9315221b0c28f445d82e623ba220cae30ece0d4c5448ae30692299454d8421073e1eb41dac8e720be419409b88d28713073c0998326856f0ec48cd82b723390c3606580c5039e323c08640b7833e05a41da8069016e248407f40b7816e05a40b2838900d219043bc83b510fa47bc220819b00d22784494835323f2142453140b7833e066c1a98169061a0d2403485970f8202dc4f189d3139a29ec4ed40b78f82022c1da91c3018a466c8ce939d016e47e408685330a8605242bc858b00c600ec01c803d00fa12cc28887c51506328469b879b11162994533854b14b10c361a9816908820d24034830d13c627444e989cd0aa6190483c874b264e075c179813715f10c360b483b5192a470c034859708ba14f43a5830d1216243453391f91916266c8e38879039e08d48a18a5d04ee172c26186ab068a4642186c74b02ee18dc8c784b309a2132c261810d018e0c3229ec0691226245452a91f90c8214260e784f786121e6a22ec069076a32545448a9b14ca0b340eb86411e1e0c240b8816f1c811106034816906cb0ed407fc99b01fe3f621acc36512e105a60cd8168823b1bc408e415786b2055a1bdc45d06f5038e0718568828f11040a3441b8882106a221c0dd0885113e156858e859f1584167441780d24af210ac0bb04290ff6034875c876701a4809438980d240b2193c069064d0e1e2f1853c870301a451b427d80d209f21bbc5cb07f9079636e81e483ff07fc4f24317873e1d8a128ca4d04a10b8e1c28b90852b07fc27b41af83fa06ba104c77d1da5))) (q (q (ReplayFast.packedGroup 6 0x1de42dc83ab238e129c0a485410a66419c3e583830c8221dc1a9907b060e0c2457d91ef1fb206ec46484a5008e014c448920282f7008405b40538a8214cc406805307e61112023c3831fb208cc1d5887d248221340238854816f0e0c1d580b7045a2c541b5414586aa0476197817a816f0d4c03c8355037a02dc0a2811c837b023452241458706213430085fb04ed04761aa81d107561de41a492d90c6e04740468b0b24322c4208ec3ab0ef20d2496c8355011a4a9409f81bc81b34994930407987060eac43e8779028a19047ec8afb04660c041858309060e04741d59065238e266c29981490a2a01e406c411d87063f6411a877915f643cc43c906513361ba429985cb206604720a2c349028907461d6837f15b105161aa814482f70e2c149414586a60eac09680b70ef24b640bd888306a6051409681d106fe066c57b921b254907465248a39243628d20bdc17b037b062c0db41458756051432c41b783222a5a0bdc353025a02dc0c583ab0ef24b6492f817b027e0eb456c417b83222a1209fc39d03ae4cd2059c3a1027e3edc47388eb110a417c4029075066a05ec55a82f3015e02cc4da90ff159102de03480b6831f21f492741458aba0d4c034884d0b96076c48d884d0a1a0b9a096c069031d048e31d8ab6823b09b413b82350d55016602c909681a34c8c65882f6813b13ac0348daf0d4236140e3872715d20fc499b409384ba3d32046c19f011a024c034809d016f1f2c8de409d871e0472049c093011b06441aa808c8127024c0c88355069201a405d8021016e0eb41a980d10e96252c459809d0e6a426c97f81231a9e130c17841238e96008484d9183149e28e451a83ab0ef2075c16692d902de3c3a049c191012504860348b5681270d541a480bb0a9200842cb8353033629245258421146a04841918637147e463c26184cb012504860108a49149600840cd8a3b14720e7c0ae83531469047605d83550042252c8dc887506f10346010921c816f0084911409d8042328a049c3f700fd0236010819b139501fe010819b0322290a010c19f008a0a6c010807f011a024c039859715aa26644cb8a2105fe37fc9c88122812731444c78af4811b01cc0a1907900420a6c022899704f501fe03b8bb300e501de0cf829b0faa00840228c4d00e6288417f8a17272230d41b6811d09863e940828eaf00d205c402440478d4e443c8534021833e011c0399077008e00843d3829b00e6011404688f90262432a023c19f004205943d380730536011402381b70bb206d42ef88f912fe4e445e290cb12ba25ec377831f0d8601a45ba87d3131e26b44c94021833e1e9c03981430536011403b802112d62f1404988f904f6011c873829b008a01cc5e2816511f221142d3855f0286492c068402180e6050c14d8597008a022c03f8773013a0044010897b12e61b3c25e9239142e257444380af1845027603f8773011605943d3829b00e616ec2cb8045008e27d40a28a1d08a2284450a874924724dc44438a0910d645945ef407f8f4e0a6c0398045011a25ec4b98993097a10348548a1727221d9c1c980af21e2257203bc1650f4e0a6c03985bb008a01dc4b58bc5141223e45088a1b21221aec13d8047055e1dcc50680b713ea425427a809d0faa3e9203bc7a700e6050c14d8597008a022c15c807f0ee601dc008802112f625cc4c586cf2472285c08e8523110d01de03b807f00e60a6c02282b90f4e1dcc2af84fb0116050c2dd87d5028a1cfc5088a1b09e628749688fa280ff0a6c02282b90f4e01cc0a18597011a25ec4b9898b132648e4893888680ef1e9c14d8073008a011c4bd897f13161eac9a8404784f61dfc14d8073028601140348dff0f16011c4b58bc5012628748368a0d00fe284403b812d019a439a03bc4130ac2154c6ff8bc5141a25ac504839f0f160594034814306ae27e40ae8a1b09c2167c4b080cd174601dc88d407f8e92154c0398bc5053601144b58a09073e23dc47d81650efe165c1578a1b0b3e284c2c984c507d21ccc39b8d371c5e4ddc44486c10d7e21a444b846d08de22a41118684808f01cc3c5827b0ee637fc0b280690efe0a6c0a18597008a022c09082fb143a41b45068a150e920c3450d81bd08462f7c1de8357008e0dbc1b8820913f201fc18082a50c9610ca0dec7490aa60e7c3618a070f62284c4739089110a200a090c08b00e61e2c6ff81650536165c02283cf037a0d1c0908749025a079c50a81d126e22822090c0731bfe0a6c2cb8045068e1d24090835906be4dc491c8bcb110e285c229886b22c90d7e61081d906ae2d8c31d918e86b32f246098c11140e2fba090c0450b2e0a6c6ff83470e921dcc03985a902420d649b892391786222c4428357226e2d221acc08b0f1637fc0a18a15179a2fc45d09085073e0d5c5b1815d261e30ba090c74901161e2c0b28a111792304c5f78a1702420e7c3618357015e14b43d88b5f08a2239c0eb8b4520be4cca1a3cbf91862306c9bc8bd485f701a403090cb01063c94062831f217a1f5417d430d8a924d4435c84c3015e38bc1c991c6855f0a6c02280730b2e41c4443886b1c5a44347db8a1512d6108a13dc19f011b01cc9c8808d05361f4c03980450126051414d8045141201cc2af84fb0b7601a4098835713f20d34506805d03ae3c740b78ec4828b05940a18ba12456) (ReplayFast.packedGroup 6 0x9d2009c0130046007c00d829b004206444a642758272022c1f083e50bba174413a429b802e04e404583e107ca17742e8829b04eb169413a429b8042005c119837d0bba17443598069032223b449e4139855e04e4022829a8563067c14942af849204e60348139002e08cc157808d137e0df44de849d0bc217443a385dd1f361f2c4dc86ad232504e600b8233055e02344df837d137a02ec0278138855f011415789bd011a2642157c045055e0ac417382af87ca13f417482f1004201a44828d9f004226a400b82330bba17443b982af13721abc96042f190f2022a174c02104910a3e1478b2e85cf02346bf42e1808a26441248021056307ac49c42af802e177400f838704760ea441c429b8042324a0d0c1a11a950a4e02288fc851f2db48948e8284eb470424384dd0d5909ce1308232848b09141398232848f09d41238232846b116c7fe8484846708cc1498b9b051e29cc02286eb0536065c11a8a0485370a3c3694293851e0084369428f808a0d54375427b87421f8211ac3530cc908ce02283490dd507be2ca926c83cf230434081e3808a30920edc045169104266358109207637da0e7c2411c7e140c73441bf84b2093476385031e5d06f61328f7283773f8c0f7416b859a2ed20b4cc0117ba06dc5bb414f837e2b720a2c4e31b1104fe2d3873a827302344e1412d85362b7a091c29b15b103a62ad90ae816747f415880e901e638e202cc1d71f6e0e7c174852111cd015e1658362808f167417040178692015c1aa8017008e1dcc1a983830e860c2c8e481bc80af011c096805910c60d5400b830b1cba1d0c1c788b300ad016600b8047063a0e0c3c78276802f0d54023801707b241742d383a9025a0e3c4598353037a0e941d483a700af0fbc8dc808d254a051456c8adf05d22a5a00bc0470706005c995914480a712ac25684190655007603e81070222138c68a4017869204b41c183dd008e1dcc408801702ca21e41b8836f013e0c1c4cf879304ed005e023877302420d540968383003a21f4408838f11660d4c00b83fd16f6014c0f1929f00b204cc02b8107148a0644059892f227102ce0c88afd15d62bc45038af280af0c2435285a701661d3c32c8fdd0036014402b85310a8e043425a84b30c561adc522819b0246463453241238b2e066c7178a6880b31dcc1fe85a709f604e440887bf106e145c193826d26fe0d9c083811106a21632029c0470ee6005c1fe86a50cee169c1aa8139025a0e0c00e887d10220e3c459835300a60dac134832700b202cc7ee874f0a8e014408684b32372048c0cd918b06fe4a9431b82cd2171048e09f918d0b2e463c31b812281674c5c03a909680b313ec08381111122196446e92410c3a10fc02c40538b4e0c1c18488370a2e19649bf8890802f011c3b9812106aa04e40968383071e22cc1a981bd00a6422c1b5836f226a16141348b7b064e04d400b8039029e0444448865911ba4b0a029c355037a0fbc1838053250234a410291b9011a05ac95280b3028b062c1bf8b3f05d22c42059d18b152e291c56c80b315bd014e1f7808d00a604fc0c58b3f16722c441748b0a827f2a5c5238a85027e2b62096c355008e1dcc1c1812d0616472408e412d808e04b43e68d52825b011c096835511660d4c0a2895302d227ea0c7c31b0f7d04b61aa812d02bb0ea408e412d808e1dcc1c1814502ca0dbc18383091f820d241a98c9507061e6a061c54d0eb102de3a4909a813b38c471285031bdd011e096809d10ee030c05b809d20f6011c1a9815d171632045f58add181623449c4839f20be239c0cb8a2d10f219b4636415d86a6027405b80c302ba0ea464a838310fa06ec5ad8c0912de1d2484d80bb031e41ec8d441bb86a6027405b80c302ba0e0c1d4887d027a1d340dd817b16a2255c84d839f017643ac473888520be158c19a873105e6065c4fd838912b506ee04e80c3016e1d341a9815d0752325483d838310fa06dc47a8be9213602ec147818f92b6073c099879a82bb41ec56d8a9714c22a141cf83b521d5030e05b809d008e32141a48c8307520d4c8c58c9520f62b7c1a98b8d13860e0c1d4887d0186256c0e7909b0f3604cc63b40c391362b7a05bc021013b04b4023835306aa063c1aa835301b20d541bc8349011a0d5405b804706a60e0c0c8894b03361d9c2cb8a4b1476108451c89090376241c2a981d71ba243440ae84b3023a18b431d8a490e4a28fc04e83dd0d6e4e1c520851f1e3a01fc0b780c322ce425c76241b7a7120e7c424912e816f011c1a98355016e063e5228349031e2cfc59d8a4716162c4459e918b073e4e2442490e8831f22940c58adb036e2a140c78adc837728ec1cf8a38816f0d541a980d9008e02341aa83d906a60e0c0c881390692252c27d91b906f2066c2a98767147628e40eb839f21a218ec51f855d00ba02dc7708f10831f0e8c42490a2816f0c6c18e8307211640c2023c353008e02dc0bd88770706190418383090ef22bec1d58c950f3505ee0108b88816f011c03cc3552371007600f8015001a00740c74053971231ec59d8c09027e2fa2023c0b727520e0c05b864110ee0d4c83d830706120eac0b2877915f647bc03c887d0b721f2c83291c7133614e425386b702f6011c43c808b23f22bfc3cd8a6116b62dbc5c385b116f9011e0bd80b702ca419429c899b00f2)) (q (ReplayFast.packedGroup 6 0x8c4119422f845e08ca0e3c1c70465074e11e81d284ef1a841194271847a1ac2136c23d0d6508ee11e823a84c309dc119425584e208ca116c6a50465084e1368232840b08f435641f9845a08ca0e8c811046506fe3548232834705a463e88c1002e08cc1be81a300d23174358832d0609068e4608169037e07440d18ad90316005c0348365000f118c001800683ef23040e7c35503a105a60b481bf86aa23020b4cad9118205a40c58b39075205940df919d034506fe46088b318fe2a645f38017046606fc1a98343170d06fe460818b16720d4c64a4169869223020abc58d1ffa1182054c04501520d5459040a9804241ec460406782e20e140548f57070a02a400b8233022e019c777826f04c21fec67787cd0f26092c1d381691ca608140fc8f0f1e3e055c8e38173a37218dc0e84169870a045c00b823304c21e3c3e68eef194e196481f8f0f205e07dc05d8e070eae48ec24590b5061226d2033c349022e0e140548017046609bc3fd826119de019c7ab879304963ca405b4067802e08cc1c2811714e202a400b8233070a045c13787fb04c222cc677879304960e9c7a480a500cd02a600b8233070a045c13787fb04c222cc677825502e61f343c9878d02d2092c1b383610b1a3bfc0df90b3039e019c16f80a901f62de423c8f0080cf28044fb83a100ce27a20e7d19d016d06fe08b8385002e08cc3fd83611dfe0d9c4598349002e08cc16c87cd153206fc1aa919d03a106fe00b823305b20b5c5148a33074200844f94173802e08cc1c2811714e105a600b823304aa0e1408b82610f9a1e3c3c691c902d202dc16c817302b207420b9cdf5040a07ec6538ede82d3045c193415582aa09641208dd682ab37641268e00827302ec027c04f0272096412d8e9d1d56140c722413f8ec204fc85a821304863b242818f38822f0c7408b413987ea09944af411782aa045c00b838506363f8c3bf82330ee60d54183908b239241743d180b70f9a181c91381d1237204740e9846315fe0b6431b86590271055608b8385060e0daa09cc1391ed9045e00b838507b2243c18e8307001a045c3ce413f837e073c4af4117802e0e9c7d682e2816f0d5406c407f92a6019e01089fa809f42d4109825d1daa3e0c2818f94800f320c59d8c811e520d541a48c0915b62fa41a981b702f5000e0b4807f069204fc027800306aa045c52380b70176001c98a8b28800f000c3a4813f009e045c1aa8a47162202dc05d835315ee169409e855b1286005c119837d0b461d9c89b863b00ce233446790d10f0e219c00383930e620d140aa82d1025a046c59a8517081a10ba08bc13f009e000c1aa8353002e08cc1be818b152e29841d0827b0562045c05d88c50e6244dc8178ab4809f005c119813f06fa000c0348c690f9e0f6402780bb10fa05ca09fc003002e08cc09f8f2907520d4c5f58b8b06920b046058c95063104fe1aa8c9a8027004c09f40cd80260332030c01300c1025e009809686c7004c20f435f80261daa1acc01310a50d460098376868f004c2b7407b802601ea0afc01302bd0cee0098cb28663004c19d410f8026043a197c01321ad0cae0098740863f004c9a1430d802643b2180c01319d10bfe009864a85f7004c3a842f780264162178c013103d0ba6009895a85cf004c7e542e180261b6a15cc01321090ade009909684cf004c42b420b80263f3a0e1c0130bc90096009802482e7004c1d4906512b614cc0b9407f804201fa0a7d0eb109203d203fc16903360d54001814f0322005c119837d011a23841aa83491476241c2cb801704661cc41a2902f147e099c1d6812d00fe48e44458353110a44dc06c412d802613ac2d284fb129d000e0018c8506aa100a001c013025a0d5456f89c10416000c19881c28007004c034801704660df44e0835515be1f3c00180390387062c0e18b3e841704b41a48353171a0d5456f918b181a426c05d87ff18b2004c1aa8adf002e08cc89b863b00ce23340c5881d167e082c15b8bec82e70cc4376412d86aa066c096894a82d305a40a2c14518c505a617082b905c20b9c0b98013069202dc05d82b706a605a2173c19b05c30d5456080210322290215cc19b18c10ac6716912f08e5099e2d18266855f0a8c0f6429d802e29c4119427384ee09ca14dc045163108ae1968017008a08aa149c2b9182e30b425f8c4084eb01146b542679686099a124cd79173e33b20d3ceb11d3e140c724417da38e267c0be8fae8343011460b417383162cc20a2c02103222cca09ccecf1e8e22fc7af408b8d3e08ca011c16516e9007e0da81b108ea1fec119401b802606d48b84013803e064409c80130b4e0f8401193810e62007c2cb802105c222cc00d892b12a225243a48821232224ec25993728047007c0c8801f00424e6a00fc2e11afe04e449f80128037004c495801b071e07ac1f1808b07ca006c27c845f02e6004c1c793968037004c09c893f11e1004e00982490562011400d83e301160f9427c845f02e60374009892b0ebe24e200dc01b002624ac2ee85d70ba21aac00f80230ca201144ba899512f2263431a867d0fae3e9a011c139028a022a00fc013052609240d380130fae0a4c00d85d10bba1aac4ca8979229a263200dc013049204e446c81a08027006c0098017046617742e886b3137e26a41be868301560a74756401b802e) (ReplayFast.packedGroup 6 0x6040be84e709d2160429a85730a561234303824d06ba112a126c0690c0e072401a86130cd226dc32483a7022e039c37087d51b0d090601a81c9839232ec1208cb4839309341218d72830316042b9848d037e005c0be84e706361f5c6c3802f199905f62c08573090d02fe2c285830b0214e42b98645119613a45d08181017e0f9205bc0b704dd05ee73583b71d1104ce09982411d121bdc74641339cde1bdc73540b7996a094c65540919e9a097c779408d811a01e40468017053a09c40e4866904da0e0438d85fb07520d544be91c706a63ebc1d68f29054a05ec2998541144609449748090811b005c0e48669053a09b430383810c060f6c4e480b7017616ac39a8379075242a40b2818502fa031404640b787020f6400b829d039219a413686050c060d240da8353016e10040998402816f005c14e8271039219a413686070c0a0e0438d860307b63c8c1a081b5023a02dc088810d00a214ec04d82b70f350e0603481c90cd2005c14e826d0c0e29c21bcc35506070de464d42bb86aa05ca14ec017039219a41818ebf0bf6489c034829d0f261e347298353002e0e04459823300ce0d540b982bb123e3ca41d4817c857719a416c8e4d196a39dc1c7888d0576381214ec1c9060601a4913829c860707243348303070a003434b84230f9a0a720e4c069041601a43038423060e0c740e4841e8847005c1a981d288430d4c08b441f8416005c8f98043007e04fc05d441987560daa20bc3e313d910361ed820a87e30fc408e417382e60362158d1bf019a0b9a046c967011a2b720bec34312fa0ac40be4403a302145a200cfaf12fa0c321fbc117136d0f86303803f03a50ee631d8e0c876f090473e41bd9eae06f474143a381360eb21bdc79f07ee1e721b7c5510fb90c0e1d1801682ef00b41f040a182ee0282131c37b002d038e14280e28023173c00842558e26113a109c26304a9082e3fd821284130edc43e820b06de082418181c286a3026c1dc401180220d421fbc76f065d07262bb8b8482c7011460d40eb86e21fe419640a382c60cb2029c0530f4a0fdc0758de481330724130400580a6001407580a31bc9014e029809887ff3a8c12d8e7a8243181c09043f980961fc424f43f78146217c3d2422598860f3c11243f58ae2206c42788190fd6185c02585eb08522c4c31f92c100d50fc600191b88147217c05143ef80422fd21f1c02114310f46171810c879f008462143a58042346213fc27f080240d21b2c04507a1040655f89dd099a12ec63240efa22e1f4a075c0ef01ca3762029c0eb00a5026671b81010131025e3858717012d016e02d88da83e3131c60b405f80be07c21acc4811bf10bb602282ec8527041c4ef41f7a7223ca432241db83b6286426781a283b713342658a1a838b099c912419d80420f3a0b0c6f1008a05820c9c04516c905862cc84c3184104a658f8b1b09862c8206fc045052502860fb81930245023e094802480ef13a40474073802e076a029c85f1c6e037c73d4007801e01cc00384df018e11645f091c50a8210643ef80530dce05843358c0507c9008e83482b8800f003c039836d018a01dc0228007185a008c623876700d208cc0d88165077a02849c8932d030e08241ac8aa9029614cc37280430076067430d933d182d01ce0038163001e08cc0228077188e01cc03481c51f3101ce35b86b917c630b2011c007025601a403985a902c6008a1aec2190785008e3b9879f0622008a039cf2900e50c966d3826b999a09646c3423582ca0ef48cf407382c60d942d4816306861dcc6cf80730f3e369c1928d0302ea3332039c34306ba05f2003c16310c60d540bb8073000d058e0b18235001e045c3e7423586a6058a0e5c077186d058e00787d482c3058c8b0400f89d6003c08641218c021c82007c4eb095e003c13b860709d60f0c088400f8242003c2d284eb261a0b4487b87f8825701140108c44824302e405f81b106e2010c1f1400f83960fc400783f302c2005c135858700d2048461d83c102560c9498787a30fa60e920b0c1cb07e2003c1f981610a02031c06284eb036216ec16881d3046a172c30087210e4e0fbc17443f38c0e074c13b43f189d606c405f80b90a5200921f7c7b90ddd072e05c80bf0362072c1f143e98fa60a3a1f2c5bb235a06c40128043090d0f8e012831b060e42021f0c5eb085207fa1e7c191053508f614d819103c5073e0c88b18832b31140108194825b16942728459220204b2091c1cf1492048c1fc41cf87f205dc0e742338466068c03b81ce846701140d180771a3103fe11e80fe837708f40dd4013802608ca1e3d23d046509ae1358232802f005c11940d381a608ca1a0c23d06810c5618a8232869f0d3c119424b847a092a1e1c23d19b90ee611e867086f708f41bd43b5847a17da06ac0d504650ece3d982328763105c1194347868e08ca1d6c23d1f590e9e11e8c96874b260411943a3847a273a1c8c23d0b790e3e11e86888717424c11943898f3208ca1c3c23d20510e0e11e8b0c857708f415d40e7847a039a1bfd1bb04650dde11e8f1e86e336141194365980e08ca1b0cfc104650d1611e8b2a868708f4339432d9b5e08ca18cc23d0a1d07960f2823285f70bec1194305847a337a171c23d1a150b4611e8fe2856308f47e9427b8d2608ca0e4c1c9046509a613482328463)))) (q (q (q (ReplayFast.packedGroup 6 0x1a406d8272823301a438e8f9681b701a406d806900a21bc406e821b041a3e3478d81771f0644b47f740db8432386a028c06904e6014406d82d12619036e0078357041d0146034800f03620dc418a81c703be01447c6923b0b4a083c5dd909d062204c408c82b880a301a400781df1ea209141b884eb0de20374316872100a23adc8ac87a91e350146028809b055a036c10787950951077e0348f51048a3a2c00b84eb1f123e5c06e8e1b22ea009c14082891f1a1c8421582ad05663c6c14a81df05060ca41288f7a851301a414086f10e224a9c7c98f1b050e0e6424f428180d207ec1038f1b254e3e32107c2811195060601d8181041e172c0e94281807206b205dc06901763e5207fc06901fd024603480911dd1094e1d1810c812301a4048825304b2394213ac0390fad098e39c83eb17a60b045b3420586fa04aa0eccc37185612dc55f41bd861a439a079cc7505f231e204ec6df013a03cc0d341a38042068a0d2c28902f20f4c5834173834a3a0a0b3c531229104e630181358cd2081208ec04503b1045e0d281bc80ff09cc00b83c30c160b4403f40bb9eaa0974747403980d200e413983d90072005c034835305a20c7403fc31b00fe145c183908a80ff04e400b407784b23782033c25b04ca3762020cf511f1a1bdc7c94039802e01a40b980bb06a600e4105831b05a20c7409f403982e60d4c1aa8067011a005c034826300721e4c3e6878d0f1e045c01a8d070b1a367c0b3811d064e0aec09a8e5315fe196201cc08d00ce01a4131817306a60f641aa801700ee0eb4845804100720fdc168871b090d0106046846300ce005c03483830c0602fc95183f10e5a472201cc01702e60d5405d806700d22724193803906061cd48dc4039802e02341a9835507b201dc1d6866900d2007c15a8f291c0a01fc01c804106ee09d44484173858602342d28355002e01a414e866905020c2410283872632394c299906506a605ca184c01700d20a04033829d0cd20b0c1aa878d0f1e0c648e4835302e619647294281811a019c034829d04c60b0c27d8355002e0a044db8d9f02390a76034820b06aa0a742108069011a118c033841907e10a76034806705390b0e1aa8069003e023423180670f961f3438d82c3053a0fc2161c08d0b4a118c131848707f60fc415ac3a9080102b616f80ac82f705ec5ae8b72826704cc12186f704b23cfa14ec3a906d50a06140835307ed0a06303871b02220d4c1e14067860e0c2c03341858df61c047a8406784d2023403385a509f6005c034840d030a0d9c23d8d07220506162d283090a2d019e05d835504d2023400b80690416272401a8d0706ce0f641a98077075a0da42418067030a3ca41bb84f700fd019e00b91b901b21cd418183090f921f34033823305b2257a03bc09b12fa04740868077020d09d6935838684d301a4139425f87a21c82128c7b90795008e0a180c51742008c08341f1899607c2016c02d07e9077e02587f103bd093604a80b484930084554412f80420f5a047c12f011d08e60108ad084530e940d14103820602b2113c695017d074624a84cb0535064e02282248157064c0558274834b069412e8259035b01a47cb41a59d5a096c0b1c0691d21048e32d812300da179a091c65b00da058c31c80450359028609181a30142069459041b5836206d412341c9a5ea16320dcce971d261bcc74a4181841e14ea048c0911cf5057e2058880817f06d411c81c4816f0ad436640ab80422d9201ac0b704de096412f8d0c805f02ac18d8069005e0b44106815f037100be05584fb225616042b983c7063606040178ced02ea32d2017c31d0636093405f81810f0202ac0e383070086183421184fb225606c427f802f1952331c65c847f05860d1c01a8d210fb6209443d8cc90c3618946628caf04a207f446a415f817e1dfc29a8537048208a44db86130c561c3419240bf80d20c7405585850b0602fc10d830705a2089c1b940bf8156010c306842309f644ac0af82d106ae02fa0afc0ab0086183421184fb225606c42c181d1039210ec10c830704920fcc1d9872702be1f4a124c0ab09f644ac2c181d10636010c3068423049109460178701198509263eb80cf1b4d072605584fb225616042b983c70156010c306842309f644ac29a852b089a13a423f87d71b82371c6c38ca5199a1bf40798a30837306e40e48180845302ac16882410c92184a113c26912d102ae18d80aa842f011461441c9998e096c65a41b9837208a46b941b984b209946be40ab863a02aa0bec719244d02ae034817d083a06c429a852b0156112c2238249049a06e46548cc1196a085c1f68d450e32489c42c8cc9006a3fac14086610392089a0dcc02f03710936665802f1b05085e27d85730176160c3d18cc704a2011461e40ab8156161403486070076160c10c830703a609a41b941b99b0633b46bc83ed10b2200469083071ae106060348216815701a40be858309f615cc3d180ab002e01140c0829d04a230f412685830ae601a43d184fb008a06e461e425189f609443c08829157d0a762f78cc684a309442358db90f02364a128ccbb0f02332a124c24903720932124cccb037300bc12440ab8b0615cc3d184fb030206e405d80ab157d06e641481b904ca09366548503198102ae27d8045015630f41be8cba830334041908cca82fb) (ReplayFast.packedGroup 6 0x1a400f401380d2004a118c06904c101260348048845f01a4137422980d22272112c06925ed087603490d8841f01a44da420b80d20a3a103c0690c81080e0348300840301a41a241ff80d238aa0fec06910f907ee034852683eb01a468341ed80d2394a0f2c0692115077e0348e8883bb01a46cd41b580d236620d9c0690f3d06be0348f18835b01a46ca41ab80d23a120d2c0691f0906160348f38830301a47a5417980d2364a0bbc0690f39054e03487a0827701a47a9412980d23e3a091c0691e1104860348ed6823301a464e411580d2369a089c069193d03de0348f4e81df01a478740e380d23a1a06dc0691bb503660348e7681a301a470340b580d23d0a050c0691e59027e0348e02813701a47c5409580d23e42049c0691c39023e0348eb880ff01a47ab407384b20974000406b80ce383a02ac05500d201ac0498e8680d709941ff405580023d9c12c8ea280a301a41ee404d879e18d4020c021182d00de0228021185900ce034820a80571e2c15c402980d229c2013c0691fb1008e1ab8644801300e43e8400180d23e5c01c80450012000420b400980d200247a8401580d20912004c0f71d15000603480091e3600040f98026801300041068268800301a400480291d6e3d440198f93051a000400a8f8d00822d4c10181fd040e3c1478d8e1b0b2200ec2e5804c802b01a400480291d6e3d440198f93051a000400a8f1b0046386c01b81f51e0a180401d802b009b108c175403780d2009e0138272804701a40148eb700123d440198f93051a00040fd8f970072098c039401580d200240148eb71ea200cc7c9828d000218840f6900b255a20f400a85cd1c363c14123823b040201ca004c06904e601a40148eb71ea200cc7c9828d000203740118f1b0356013401381f303f607f470d8f8d060a3a2c04a802b00121d947c1402b80d21be43ab8f88804f01a47a880331f26000401386f900823e2410d87570055009e0348f5100523adc0198f930532400c41780dd051a0114177402380d200a475b8f5100663e4c146800101ba3a2c122809505463dec0118051006e01545b8842d1f1a009c70d89b306aa0f4c5b3402780d2009c2148f831fde0b44231900480ab00a42f6403780d2008c028824505460834034802900664b5c1228eb71f2600045bf84931f1213a401b809f05250146034803300020142011c069006600040118051907a0102011c06903e63d440da800100a210b47c682071c3626cc1aa80230245014603481f3048a0a8c7a88001006e386c103883d1f1900de03481b50052000401d808305ce01fc050403380d209a40198f1b0002091431282a71fae1644969403380d209cc01481070066000410e885c806701a412280691f1a01a47a880291d6e29d440c87f5050a013400080dd1d16025407180b5092205e47bd82ab06da1ee47cb402b820e00a6034800101ba3d4401581051c3609140d680290776095441182e3094a3f5c3078f8d1ef63c6c10383d300960a0c0ee402980d200ac0828e1b1d16009c1398f51000203747c98029008220f478d803302a604ea019c1fb00960a1c2fe402b80d200ac0d680391f123d44000801b0df206147c98f8d0c362d04034802b1f1200040d68039003606147c6843d022100ae0348f89005206147c68f510df23e4c30d81ad007200046ce87d50fae3fb43da8f7b07a60894036802b018e450c122402b825207444929394805306b400080390037011411440018052000408580010052006c06d82b3006e1c82000c06900563e0c0148e1b01b6037427681191f2e3e3438a84290bd63d447c9820716de4a2445087eb0072189c000402b80d200a400d80db006600ac7c6803780d20914953810a806701a402884ed02ed00ae034862d0036036c0158eb705661c82015c029015e042a014c0690036015406d802909da09cc9d1802b069a0602015c069003606cc01480db09da015413993a3063e3d440828eb71f2e00e40158b7b034a0cf47bd402b80d2006c0d9802901b613b402a827327460c7c02880371f06041475b8f97007209147a882a3045e3dec1e98179072a157c047831d0a2900a60348029003601540d980db00a203747c487210c42101493185ad1f060ca47458273048a119c019803b02420c1415792a70462070c0f282fd1d6e1ca408980d11ef100a6034801b00aa036c94982a70489006e03480511e3600a470d802b1f0610147c68f5103fa06d430b803d01b61bc406e8273048a3fbc168912b010601d42be8eb70136006c15b8c3b01b100de034924d04e500ae0348f1b005601a47c680291c36036c0288f5103fa00dc75b81051d16091412f8f8908ce005c0228b60806f01a42f586f101ba01341428a75169a06bc40c83cd0fea3a2c036824c805701a4139806902323c6c0148e1b01b601440158e8a801301a41ef830706363de476a8115006e002441a82ec805701a418280171f120f9c23381ad0e220c7418d802b157e3c8c28b8871041e0d6c2bb80ee805701a418e831b27263e52014c069005207ec7a8402980d20144014806b083a00ac7c181779fde09ca015c0690de203740bb84271f1a04647c4402980d200ac0148f0502770c6c76a406b80d2012c37880dd00d61fb442781df1f1a04ec0ff8f050bd20c747ca41df80d203747cb80690e223e4c1fc8f5081b7)) (q (ReplayFast.packedGroup 6 0x1c8417180148007000c102401b8006006a0ecc00303b102de00180b6809b000c026411d800604720e8c00303a104be001812e847b000c11e42178006085a111c00304450bb6001841685d7000c1f741cb8006072a173c00306c90a6e001829a85cb000c24a41db8006076a06fc00301bd0586001816081cf000c07342e18006123a0f1c00303c5079e00181e681a7000c06942dd800622c20a5c0030295084600182108517000c14542578006095a167c00307290b0e0018fec8583000c71e406d800601b213ec00304f90af60018c868577000c5b242b98006261a15ac00313050ace0018934855f000c4c242ad8006309a155c00318490a9e0018a128547000c58d429f800630b214ec003186d0a660018c44852b000c554428380061f52139c00317a109be0018b0e848b000c58e422180062c9a0e2c0031479070600183ca82df000c623411f9f3a109c7cf40979122088405540238006025c08f869d04de0b4401181650061047e00180970046162c47f826909ce1834021840707fa1f4c08b410980061f4a04bc01f012e0b44134801f012e0b4401186050d1a04240194097812e1b24346802319220af400181c0812f025c34c860d04d1025e01181090416008c04b81098b1615fc2c28579071e1b5c0e24097802a00cc04b870d08fe008c2bc831b06ba0834183831d20ae0cec29781cf20621fe2011c00302121a74011811f048a1de43e9411f84e605ba011c1090046047c122c00301f209f4241411f82de008e014800302121a74302847f023e06c401182830d96191c17b835f04890a0e00181b105060f4412241cf8a5e40f2084c00304d203e413e81cf08fa11dc2c68109022d0a0e3dd83308213000c3bc8108839f073c01141c1802227b2011c023023f0b4408f816f83ea09a401a848282830df40ca411f85a209ca084c7730fa503e627d802f0ff1038e00180f880fb000c010848e808f000c24a859713da232c0ce8047069a2c3c01880ab01c60424276862d032601f45c08003038101f600188cb13da020c2b0834d161e050424a8597126a04c4855908f00fa2e0401284b722ce2c6a071c003008e00c40558295119627b4041819d003601240e880e3163a04c406740e38006232c4f682990929011e00188cb0342000c465804720ee0a0c0ca4047800601040c9819d092a13144f688cb042a011c58d811f21de006c0b6816f09ca038a14cc19300060d3458785491a6e222c44293272192006c3168108852b000c14a84950b2e0a640c9411f8006085469b888b10ca22244348597126e24cc020839521de164c0b6835708de11c4055845508ae19ec31c836f0822103c08f873303250a6600188cb13da12540ce9077069a2c3c14c801b03a20bd214cc003069a2c3c084862d1702070625b81a914be2c6a084c00309da1584041834d03e6202c167917f063607040848b1a852b000c4f688cb032a09d401880ab216e0a0e0018193092a232c0ce804105ca222c4429137069a2c3a018c00300610a06001927a8493000c0108c46833b000c0ce8c24843f000c14f41fd810601020cac0030329054e2ba858702a501f62ae807d221107c68a3804083470cac12841938006064a09bc2470e3601a204ac21f012903e6010839a8023011400181fd06ea0a641f1812b15aa000c1e78bb30492081c17983c10082068c31a80f90d6e0a0437180c700220a3484a818704d60fbc09b81f10e964bbc65688c5119a210c45d833505061c1a140c003008203e435b81a3079e2ecc12480370b620a5207cc00303460f3c5d9824902ca1de43aa8c7305020fbc063828d01f200da14cc3c121520a6201bc003006d0a660cb8293800609220fec1fd0525015e00180ab025e015a0fec0030efe4eac3bf8027078207f49d4899b05d21c5438682870221009e00180270fae31d406387e28403080456b429590ee0fba149c16507824354130416b8d7a12f40b582dd116a159443584968023000c1e081650ef24e5422c8ad70a6e140427f87c3019a0b84252801083430d5c0554041808a000c0d080410aa9068600181a08157011400180aa851f4ad403040938e2e1c6404941df8852077a146c00300422f42144c0030fae0122143c03b04d104ae001812a8083000c0204281879244743e2427380061de43b9826f8fa600a20d2c0030885024e0d28093084e026a130c0030c89042625b8108839f09a41308014801f0114001826f03c6003c0e7426f84d2118c137400f84d2003c135826f88d2098c7dc805484d7000c01081e284c30444182825e83ef000c95884cb09a2153a011c003004507ae00181f682bb457409cc00306b5045600181ea811b0c74014803304d21e3c09c4079800627b2028c26b022900e600187430fae082c4db8116802f232c001c0170072000c0468116800701441d5826108420574231800300f1098e235826504ba060205dceab1d02096c05d407980f20ea40284261802e00e401440518072014212ac2d106360c74027415d80720d540ae805080d301a4283413380d204ca08bc069022d0906034824082f701a40bd403580d200d20e4c0690391093e034824e813301a404c40eb80d203aa104c0690411028e03480a284a301a41bd413f80d204fa126c06916b1091e0348396809f01a4027423580d208d2122c06907d108ee034832c803f) (ReplayFast.packedGroup 6 0x21e0ff80a5008212cc89582610ac21124222808708260954080406f8b4e16a402a80010aea1e4c3cb806f03fe029402081ff225612cc105922701761c949c183050c9e0f8404e81008177082c17180e4814b134c26481e280df01543c985a70b5244ac00085790aea029403782190082181c10592270966042c0e182e307460d8c323838d018a0aa410480dd0176047a037c0a5008216a402a87930aea0004303820b244e169c89584b30af20f0c1d7806f02160e3406282a901ba047c85980bb83c60a6c0a283a1057d02962d480550f260004303820b244e19a43cb85a7225606c42598c0f0786070c083877b05fd015613487930051012e02081f7098e078a016c06905c6031c0f8823c8003015413485a70b5200b402a804b0af2045c0528791050e088c082912b03620004131823d157e06f4461920b009d00060b88000814b00b40b8800e8137096413281751da101563c9809b00aa00a4050c60706b9026e3c985a70b5244ac01440558f2600a4016800f04b21e4c02585a91ec601540be820a80ab00b400782590f26012c2d4820b1c223dbc9138429008213b4052404b805a01543c9809b04b23da2016c5a70b52012c134912b00da00b400d80bb1cfe079c340826b014102ee2d38135009616a42d3804504d244ac036802d00360b6405582c702e61e4400a801f02660c3c0548273039a05e2054c02101dd01b673c8e9d04b606aa016c1930b4e00b4025805509da01142d480e300da0b3a025c02d0b4e16a43c98ea5041600a40be912b244e181c7548e9f09da0104214835d1bc500b62d385a903fe00b47418ea5022e082c01482d7058a1e5c0be912b244e02ac7588ea91d3e1c3c2f48eaf043208346f18e630852012c9389267251100b60ff85a70b521e4c3c8826900aa098405d912b02a200b427a80a901ce39e40a8812481cf039c12d8087001d02a63c98e7f05be02a40c88168805b169c2d4879304d244ac3c880bb0e3a050473f8e9d1d4e0b5c16280ab043208346f0802d1cc10506134814105ae096c0558219001d050673c8125860e0c6c73a81251c8104ee74d8ddd1d4211241144135808a08e414e41338b4e16a4099879304d244ac0274133805244ac0d340ef808a03ba096c045032904ae73e8f6b08d63d7a094c281042103ae09680ea823f047c710411d808a09ba08cc28300221edc21b4113803601b40e840ff808a050207bc109005103c66cf807881df064402340dd883a047206dc02b032503661be828a81a33d742148f64814b03c40ff406982c2078c25c8039808a0a7a011c2930389003e05280690002059c01180390082036408b80d1261a003c38e81df0355034603480230002006c33f80d11202023406d80dd008a0a6206ec069000219fc09581910515036e2d4913281a301a400080a500361a0406c803909de079c07080c70141027e171914701920d0a01cc0a502220294276801b00d2000434080a509d209a400a8039157e038417181290436027a050c1910535027e034825504d100e603480010d0219fc05284ed09d2008c134855d00721a6c10b402380d2000400a80a5004603642768439003604a417180e0804701a41348fef0ff2169401180a5011a427400b80938022001a034c0690066036405083330142010403480db02f603dc0498429013d0286070806901b2029427680330c0e13a40248391076a107406d817b01ba006c09980d1014203bc07cc0ff050503be0198017041a0d3428c40db81b201a401980a50e32036c07e85d3043620ea06dc0d90e3201a43a2803281b30444052409f81b6090c04f40938356090c0c24069814a19a406c809301de01a4085860506ee0e8c0608ebf026a1dcc07c827d022503e607c822e8227007c241809700860bc2077c09301b2029400f80ef039e120423f84e9011a010409d8607136e1e3408c811304960d641b38179844e0a0a089c1dd035a10a40894119823205e421481b48277029404981cf01b20a24240813a839f029404980ef01b209c49138793027706841ea809681df0124049c0d9014a03bc0e184ed027601040148fef0125070e08582e30e4903be06c80a50e3601a4085802306ee03ba07ec5fb0e3213a475f40d981c2029408883a30bf60b8c05f871905060122052c1ff014a03f406c81fe814b029406d413b88fe1c6438d84e7048e010209bc76d226504a6153813b0dfa04a207bc0d1026e03da06cc0f101b1059e068825d01b503be08582050c0a1c34334826d0f1e03bc7f7809681df042c1028669003e059c0e7877b0385028607b80ef014204ec14880d8831f0c740c741078a6214fc96740e1820e03820c0c3d5054a038607081fe826f10a40c04093812604da153c6f50de603da034c44900d20102114c4290081068601981f5006a092a08dc6370341034e06981c702362eb404b41ff808a0bb20f8c4b3098e07c20edc1db05560a9c26a82ac83d30114151402b805600840d4c34d002d00ae00d80bd005607fc08a80468057065405e8017003601b413780470056049c4458041110a44dc0d040bd83520042015c553246a01b42ca801b002e0acc093804124720a8c36a8d3b017a12cc020812d01d6008c1be802b0912024c11441a98782006c03e81a905d103ee08a819281cb07a417780e501f63ad2177d3a11d75040e0818054840b))) (q (q (ReplayFast.packedGroup 6 0xb403480c721fe4b5c2c4803b201a03a431680ab010a31d485682c321f500ee022803a804f00c401f81930042011400e80490c6e02ac026804f004e05dc398856306ae0a4a013c6f104f208ac38282d3004e07fa027c193009218dc055862d006200fc00886770e0a0b4c16381ff010a03cc06a404d8326012431b80ab0c5a00c401f86f104f2013433b870505a607fc008808504ea0004116807d04f6099c06a9055058641ac312814918e234ca026c03f0de209d43b680010326012431b80ab0c5a01140188011003a008403e8279009a1c1416981ff010a0a3c06a82950ac61cc410e83c123dd01360228031004200fc3b683fd053a064c31b80ab0002071c319862f0c5a09ac00882b9056a007437886790dfa012c14a85630e621ccc89988930aea201c8cb8261010a035482682131fae3be2025c11b03250126018803f0326011400e900d00872ecc149403f803a064c3a5803100421bc4022824905063edc35d88e711d2221445d803f00860104025804d0aae1c0c3ad867704561cc40bb4043808a00c400e82491f6e239c82f888503260164055839f06ae1bc414181930042011414a80f5201a075431686f104c2021402480d50002000a01fc01d006201141248fb711ce221447286430326016405586f1004200fc1ab82950ac61cc481781cb0f06271c096826107ce00041c4403f803a00c402282491f6e239c44281930e9641d4020403d832e0a52018c0fb006100d61be800e80671cc439a812d000216a40df81368063005c17281930aa6007c2cb801d006212cc2d7888b110a01e42749073008100c600e82e50b2e007c0c98031258a01e2017c001005d00c63a582e50de202ac1918a7700f201040f480310106136c2b084131fce111c2ff900080630b3426f84e903d205ac020402f81b2003a00fc045008d0076022814b05d6064408e4019832e07fa002c043000900362dc87530a89002e005800d20ee44aa006c00b007a00343049077081100360058019078a0564289400b801a002c00cc001046100360058405007a000411683c526fe37ec21d843504c200340428138801b20dc2ae827d09f60004045834b067e02ac00680750036006415b8031134100661a580ab0036095c4d084cb05c10036000814d0112006417d400b807a00163068dfb031e44aa000c005001609a41ae800b000209a4305913480170014050800b005e03e4014400b801600cc00081a1046e07d401a87730d3a00bc0b283bd176e0722005c00b0e3600a2005c0010342007400f84f1271e00ba002c00d04d200cc334800b000a3afc2fd800100aa0682002c00d04d2001400fc479006a00740784005801a09a43518033003a07fc00081a1000a0b8c05f800b015a08ca006c01f001a002c00e80010eda0234899869100f206c4303826704010036006800b244e093c12080010c0e3afc7fe8165005f007403c401f803e002c141401f80160004046806a801b007c134400b8002002c89a800b063a09a2005c01d03fe000400580290e2e1c6c01981a1000a0ddc04b400b80161a7400e800d0e3600bc895907704c100be00781ff089200fc16d8259016e04ea006c1b10002019c197800b001a09f4000805103c21dcc563400d83620004033832f04fa002c34b869d003a07fc0e982d1001a013c224802f0196041c20a83b523aa18ac10583510165013e005801d03fe0104055819305ae01941dc400b83621a5c00e81ff00021c5c38c804f03a6014c005800d00ce0cbc036831104160e8c1548235041e1b4406b406d800201ae3b981b280cf175439e8250809f1a2c38b8647034500fe2248041007e013c0688e0a809f10942158e08807f11240208f651c1a109c7af403b91860a4a018c04b22ce01a200ec01d007e007e000831d2269007601f80310076007427484df0126181c00b806701c23454027401d807600c401f86070002007c276802f1d7e489c3b88667049e16340b28607003a005c027c35703a5007e01d8031007e181c0208fef003e09f4028871b0036489c00b82e700ce0b1c007824d02aa10a4027401f807e181c00f85bb00a21c6c75f922709de199c063807b07860382028c00100a2092c105403b806200fc303801f00020444086825300760f0c0428067049e082c12080170f1a031c05c82e9002205fc0038156809f181c9138ebf02b605ea018cf29007e181c027820b002e1e3c83b806702221c6c01883e105a204fc0c1406781020f0a027c03f0142044430380e105c602fc3b98001063a06cc4d38282807f000401a81f504d200cc12581eb005200cc1348035000207d41258017007e42dc076869d0e36010411e80dd012100fe0198269002e00d40fa80010496006c01f80670052064c14186e1009d019e01982690cd2020c07e80558302025a027c26900824b8431a81ec807f044404892af0106037a016c04503b500062d4800100de00fc0438575002a12cc12f810d005a006a01fc06f0b4e16a402a912b00020c1401f8041001e013c213806b00ce01da027c06d00e609947b0403f80aa021c2d385a9225600042ba803f181e006c0c98069209a044a01fc055060a003c300808700de169c2d4912b000212cc05581d3022e0054085803f0f22027c027809b03b22afc03682d508ca39fa043c06f0b4e16a402a8001096607fc04383050205) (ReplayFast.packedGroup 6 0x1140c882b3033e000c00083bf03f60024862801f004900261df87790af600643c582028003000c00385a5001200040078027037603da004c003000e07e400a8277001204c4067812102da058a003c00d002d000e0018045051a004a002c19b007a00ec002800103f20ec2002c03b032600440cb8039000a006c14480070c6a0252002c03b007a065c01c818b05ca0044096802b0de201fc04781f3006a048c014800503f202d201ac1c7043200d201cc03d03160b9400880388077065c0c582e5007a0544015815c807309d408486d7007500460c582e5002200f2005c00b0071000600080fe807b000c16e403b805600ec1e490f4803f007c070403b879200ac0c34039822207fa01bc10d03fd002e00581fe800f001c0ff403383fa07fa018c4eb03fd00be26f81fe805b03240ff402b818a07fa00fc0c103fd006603881fe802f00041bf401380060b9a008c00106c1003600081be801713a40204007810a0102002c23f04fd000e0028877000500160d48003801a011400580030016008403c4003832600ac07d80170e96002c2cb8021000e0014001801904221b1c9b8829b024e0102005c0fb002e00140018279008a0abc172801102de0e7c00588e711d22214416801301560c5c0ff8193226e0184020401386ae000a008c0fb05ca2ecc001400b8d864e32003c00d00350016006801b000e0104008800501f6000c67180ab0ac209e4022801703ae002c0e0801919d6042400080790716011a005c00319c602ac0eb804500fa0924087874d073e07fc16580130016064a009c4db00261adc164400b8006338c055804500fa043c0ff82cb049200840eb85b70ac209e413580a7003e002c6948e5a80172cb4005917e803f02ac165839f03ae09e4022812d02121f8414e84fb00ba3c5a008c003000e0104008850b01f62ecc00f4017808a0bac08e4011801a00e401b801c800f001c20e8011008a005c10f4027810207fa00bc007002e1074008800d003b011406d8078802f107400880450251004602280110491001e00287a7001a08cc003800300fa043c0ff8193008a0bac001827906ae015a003c41d01f60b942a8800701de00041c58078800f04741cf874d05ca011415987a704f207040068233000604b40f7804700f212cc22c80eb0da200bc06c805f010206bc0eb80aa800b00e401b819103d1000e0018017001a011412480bd04c1000e00b800d008a16cc3d38233000a0bac149807d006e04f43a6839f034a07fc0638003025a000404581930ab6001c47387b10f5a1adc2b59233117a18b40af4007801a1e9c119800101161394063827920be4e2405580990836051c1604003802e01140d281ff0f4e0bac1cf874d052604f43b3912f036e239447380ab1c2622143fe905f0006064c0a7855b0ac6403419a81d50e6218b417980d28007168c3bf80031e6a1e241358677000e09a2002c017008a0a4c00b802102961b0c00687a70466005c3a6839f0f62239c474888520be21bc9c480ab003a04b4000808b0326065c2b1900d01ea07fc398862d03aa05dc051826b227601046078085000a025a00ec017001a1e9c119877f073e1b0c3a687b111d221bc00e80412276130413581ff000e03dc11d401d802e00343d38233003a1d9c1cf86c30e9a1ec4473905f271202ac4728e1304f2009c13581991e6a0d3c0ff4027a3d6098200ec6c30326030c5414019873e0e74108400d803a09e4018807d0042064c01f8011001a00640168061004d00b60228731006640bc14e40278042011414a81930022158c46386430bea0a743ff902f0626081a00cc26103fe0b4c0068031007e00440c98021008a16ec3788279028615840b283c10ef247bc1ab82bb025e18dc78b8f151a6a09d430f902b0a1a45ea009c0af01623f0c01b400d806200fc022800d0032010a006c00d006200fc008801d04f2004c01383c12749009e35b88b9110a22dc43488b510d6011413585a10326008401c806908a6408428d851d264e02ac0218011010a22e4442900d0c5a05941e0877923de0352009c00d116a21ac018826b007e00440108923007201a435e91ab015e31ca006c031007e004401386b70d7a00dc4918031004e1af401b86b7007e01f4016826100221bc4006827518f100360a18dc909f61574209800d00022e9c2d3801320b61edc158402d808a00c40ff82d30de2076c0138193004200ec01e802d045500f608d8708807707fc0108045007900b60ff80310042011401e86f30cee01140188021053a09ac0ff80a705a61adc01f80110d7a00dc2d0801d03261d2c2dd81430ac200ec016800b025500ee0a18011082601f42dd86f1007612c47df85810b12054c08c8188807700442b08143082616ec01d85450a020a84066403b8de21d4c01d83570a1900ee10e81770f6e4352016c6f30cee1db420986b704f2112c1f38a030e6205dc89985730aea151425887b700b606e414b8e5e804f011401886f1004e07fc0ed82d30e0e065c0258292804f00c401f86f1005a01a401388c510d600c413580210072408429291ab015e168422988c710d2146c421803f003a064c3a5803b06720cdc1c982f3191207940b28224807700c401f801104f201140ea812f050a0214383862d01a900b600880c725ae4e941618c74804f00c401f8011003a064c3a586f1004e)) (q (ReplayFast.packedGroup 3 0x42ce8045022a0b941519239110e222443586431c2615b424c40098006067c004400d800607ac0078045000e04b4000859d0042064400882210ece003400d90711112190c709907d032500360cf8045001a067401880368023067c0c88021008a00340ce801d000a0084000859d008a41c4445886501c200dc0318027005e02ac21882a2801b118c054800c800f001c0064009831a0022003c0030042001c077400b8066002a002c005008a0042000c005008a0004008c2bd0045003e07d82e480030004006c00303260454004c1eb05c9000602280210002157c0c88244800300840c8821509f6008407785a50af6) (ReplayFast.packedGroup 1 0x326000c08a81eb0002001402282e5008e067c00540018326000c0068009005a00ac0578007025a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28395 : (runProg 6 (evenMask 217) (s28395,get4 s28395 0) p28395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [18] [40, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [29] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h70 h78 h88 h90 h92 h93 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,Z4798,Z1001,Z1001⟩,⟨Z1778,(R Z5682 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2552 113),(R Z6806 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z184,Z3722,Z184,Z184⟩,⟨Z1152,Z4972,Z1152,Z1152⟩,⟨Z1983,(R (R Z5866 u112 112) u124 124),Z1983,Z1983⟩,⟨Z2750,(R (R Z6980 u70 70) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z372,(R Z4030 u112 112),Z372,Z372⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5217 u112 112),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6226,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,Z7455,Z2859,Z2859⟩⟩,⟨⟨(R Z772 u80 80),Z4568,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5402,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u109 Z2322 109),(R Z6484 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3176,Z7777,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1038 u88 88),Z4867,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1841,Z5761,Z1841,Z1841⟩,⟨(R u113 Z2605 113),(R Z6862 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3799,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1174,Z5012,Z1174,Z1174⟩,⟨Z2025,Z6000,Z2025,Z2025⟩,⟨Z2776,(R Z7022 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u14 Z472 14),Z4098,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u90 Z1351 90),Z5273,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2214 43),Z6332,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2889 u88 88),Z7543,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4604 u112 112),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1591,Z5466,Z1591,Z1591⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6590,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3208,(R Z7826 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1097,Z4929,Z1097,Z1097⟩,⟨Z1882,(R Z5779 u112 112),Z1882,Z1882⟩,⟨Z2653,(R (R Z6905 u70 70) u88 88),Z2653,Z2653⟩⟩,⟨⟨Z332,Z3848,Z332,Z332⟩,⟨Z1202,(R Z5031 u112 112),Z1202,Z1202⟩,⟨Z2056,(R Z6074 u70 70),Z2056,Z2056⟩,⟨Z2805,Z7207,Z2805,Z2805⟩⟩,⟨⟨(R u107 Z542 107),(R Z4233 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1395 92),(R Z5307 u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2239 107),Z6378,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2990 90),Z7603,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z906,(R Z4706 u112 112),Z906,Z906⟩,⟨(R u93 Z1614 93),Z5505,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2491 49),(R Z6686 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3261⟩⟩,⟨⟨⟨Z139,Z3639,Z139,Z139⟩,⟨Z1113,(R Z4947 u112 112),Z1113,Z1113⟩,⟨Z1939,(R Z5830 u112 112),Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R Z6955 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3880,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1218,Z5053,Z1218,Z1218⟩,⟨Z2081,Z6152,Z2081,Z2081⟩,⟨Z2831,Z7403,Z2831,Z2831⟩⟩,⟨⟨(R u109 Z657 109),Z4388,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1503 93),Z5374,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2277 107),Z6422,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3076 u28 28),(R Z7669 u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z969,Z4747,Z969,Z969⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5572 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6727 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1011 u28 28),Z4816,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1782,(R (R Z5699 u112 112) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2556 113),(R Z6822 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z188,Z3759,Z188,Z188⟩,⟨Z1156,(R Z4976 u124 124),Z1156,Z1156⟩,⟨(R Z1992 u70 70),Z5903,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2760,(R Z7004 u70 70),Z2760,Z2760⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4056,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z5229,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨Z2178,Z6298,Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R Z7460 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z776,(R Z4572 u112 112),Z776,Z776⟩,⟨(R u93 (R u90 Z1552 90) 93),(R (R Z5409 u112 112) u124 124),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u109 Z2326 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),Z7783,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1065,(R Z4894 u112 112),Z1065,Z1065⟩,⟨Z1853,Z5766,Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6870,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,Z3813,Z263,Z263⟩,⟨Z1188,(R Z5016 u112 112),Z1188,Z1188⟩,⟨Z2043,(R Z6034 u70 70),Z2043,Z2043⟩,⟨Z2780,(R (R Z7030 u64 64) u70 70),Z2780,Z2780⟩⟩,⟨⟨Z489,Z4108,Z489,Z489⟩,⟨Z1360,(R Z5280 u112 112),Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z6340,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2893,(R Z7556 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4632 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1601 93),(R Z5470 u124 124),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2363 109),(R Z6599 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3229,(R Z7852 u64 64),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,Z4933,Z1101,Z1101⟩,⟨Z1886,(R Z5783 u124 124),Z1886,Z1886⟩,⟨Z2664,(R (R Z6916 u64 64) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z336,Z3860,Z336,Z336⟩,⟨Z1206,(R Z5037 u112 112),Z1206,Z1206⟩,⟨Z2062,(R Z6090 u70 70),Z2062,Z2062⟩,⟨Z2815,Z7218,Z2815,Z2815⟩⟩,⟨⟨(R u107 Z556 107),Z4240,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 (R u90 Z1440 90) 92),Z5330,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u43 Z2243 43),Z6390,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3005 43),(R Z7652 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z921,Z4732,Z921,Z921⟩,⟨Z1618,Z5542,Z1618,Z1618⟩,⟨(R u49 Z2505 49),(R Z6700 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3294⟩⟩,⟨⟨⟨Z162,Z3672,Z162,Z162⟩,⟨Z1128,Z4951,Z1128,Z1128⟩,⟨Z1959,Z5842,Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R Z6964 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,Z3884,Z359,Z359⟩,⟨Z1223,Z5194,Z1223,Z1223⟩,⟨Z2088,Z6180,Z2088,Z2088⟩,⟨Z2836,Z7414,Z2836,Z2836⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4415,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1510 93),(R Z5379 u124 124),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2306 45),Z6438,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3117 45),(R (R Z7677 u64 64) u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z983,Z4768,Z983,Z983⟩,⟨Z1742,(R (R Z5578 u112 112) u124 124),Z1742,Z1742⟩,⟨(R u49 Z2524 49),Z6742,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,Z4859,Z1019,Z1019⟩,⟨(R u43 Z1793 43),Z5753,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2576 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z192,Z3763,Z192,Z192⟩,⟨Z1161,Z4994,Z1161,Z1161⟩,⟨Z1996,Z5970,Z1996,Z1996⟩,⟨Z2768,(R (R Z7008 u64 64) u70 70),Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4068,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u90 Z1342 90),(R Z5253 u112 112),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2203,Z6306,Z2203,Z2203⟩,⟨Z2871,(R Z7504 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4580 u124 124),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u90 Z1563 90),Z5414,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2330 45),Z6572,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3196,(R Z7790 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,Z4899,Z1072,Z1072⟩,⟨Z1862,(R Z5771 u124 124),Z1862,Z1862⟩,⟨Z2637,(R Z6883 u64 64),Z2637,Z2637⟩⟩,⟨⟨Z310,Z3820,Z310,Z310⟩,⟨Z1192,Z5020,Z1192,Z1192⟩,⟨Z2048,(R Z6050 u70 70),Z2048,Z2048⟩,⟨Z2784,(R (R Z7036 u64 64) u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u90 Z501 90),Z4200,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1381 u28 28),(R Z5287 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2229 107),Z6350,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R Z7573 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4656 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5484,Z1606,Z1606⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6622,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z4937,Z1105,Z1105⟩,⟨Z1890,(R Z5787 u124 124),Z1890,Z1890⟩,⟨(R Z2675 u124 124),(R Z6940 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z344,Z3864,Z344,Z344⟩,⟨Z1210,(R Z5042 u112 112),Z1210,Z1210⟩,⟨Z2066,Z6110,Z2066,Z2066⟩,⟨Z2819,(R Z7234 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨(R u92 Z1445 92),(R Z5335 u112 112),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2247 43),(R Z6398 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),(R Z7656 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u90 Z927 90),Z4737,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u16 Z1628 16),(R Z5546 u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2509 113),(R Z6712 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z172,Z3694,Z172,Z172⟩,⟨(R (R Z1144 u70 70) u88 88),Z4960,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1966,(R Z5853 u112 112),Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z6969 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3984,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1227,Z5200,Z1227,Z1227⟩,⟨(R Z2099 u112 112),Z6190,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2840,(R Z7426 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4512,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u93 Z1516 93),Z5386,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2313 109),(R Z6450 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3139 109),(R Z7683 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z988,(R Z4779 u112 112),Z988,Z988⟩,⟨Z1768,Z5665,Z1768,Z1768⟩,⟨(R u49 Z2528 49),Z6779,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1029 92),(R Z4863 u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u107 Z1827 107),Z5757,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),Z6851,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3771,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,Z4998,Z1167,Z1167⟩,⟨Z2018,Z5978,Z2018,Z2018⟩,⟨Z2772,(R (R Z7015 u64 64) u70 70),Z2772,Z2772⟩⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,⟨(R u92 (R u90 Z1346 90) 92),Z5269,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u43 Z2210 43),Z6320,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2878,Z7531,Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4588,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1581,Z5444,Z1581,Z1581⟩,⟨(R u45 Z2334 45),Z6582,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3202,(R Z7795 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z4923,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1875,Z5775,Z1875,Z1875⟩,⟨Z2647,(R (R Z6900 u64 64) u70 70),Z2647,Z2647⟩⟩,⟨⟨Z328,Z3828,Z328,Z328⟩,⟨(R Z1196 u88 88),Z5027,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2052,(R Z6058 u70 70),Z2052,Z2052⟩,⟨Z2795,(R Z7144 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u43 Z519 43),Z4216,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1385 u28 28),(R Z5303 u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2234 107),Z6366,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2971 u26 26),Z7598,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z883,(R Z4696 u112 112),Z883,Z883⟩,⟨(R u93 Z1610 93),(R Z5499 u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6646,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1109,Z4943,Z1109,Z1109⟩,⟨(R u109 Z1918 109),(R Z5810 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2679 u124 124),(R (R Z6945 u64 64) u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z349,Z3874,Z349,Z349⟩,⟨Z1214,(R Z5047 u112 112),Z1214,Z1214⟩,⟨Z2075,(R Z6124 u88 88),Z2075,Z2075⟩,⟨Z2823,Z7269,Z2823,Z2823⟩⟩,⟨⟨(R u92 Z605 92),Z4330,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1456 92),Z5356,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2251 43),Z6406,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3047 u124 124),(R Z7664 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z957,Z4743,Z957,Z957⟩,⟨(R u92 Z1658 92),Z5550,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2514 113),(R (R Z6719 u70 70) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3322⟩⟩,⟨⟨⟨Z178,Z3715,Z178,Z178⟩,⟨Z1148,Z4964,Z1148,Z1148⟩,⟨Z1972,Z5859,Z1972,Z1972⟩,⟨Z2737,(R (R Z6975 u70 70) u88 88),Z2737,Z2737⟩⟩,⟨⟨(R u16 Z368 16),Z4010,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5204,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6210,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,(R Z7431 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z732 16),Z4560,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u14 Z1533 14),Z5393,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 Z2317 109),(R Z6466 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7701,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z993,Z4789,Z993,Z993⟩,⟨Z1774,(R Z5669 u124 124),Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z6788,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1002,Z4803,Z1002,Z1002⟩,⟨Z1779,(R Z5688 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2553 113),Z6809,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,Z3735,Z185,Z185⟩,⟨Z1153,Z4973,Z1153,Z1153⟩,⟨Z1986,(R (R Z5867 u112 112) u124 124),Z1986,Z1986⟩,⟨Z2754,(R (R (R Z6981 u64 64) u70 70) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u16 Z373 16),(R Z4031 u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u93 Z1293 93),Z5220,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,(R Z6230 u64 64),Z2175,Z2175⟩,⟨(R Z2861 u64 64),Z7456,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4569 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1547 93),(R Z5403 u112 112),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2323 109),(R Z6486 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3179 u64 64),Z7778,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,(R Z4880 u124 124),Z1042,Z1042⟩,⟨Z1847,Z5762,Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3800,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1185,Z5013,Z1185,Z1185⟩,⟨Z2026,Z6012,Z2026,Z2026⟩,⟨Z2777,(R Z7023 u70 70),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z477 14),Z4100,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u90 Z1352 90),(R Z5274 u124 124),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2222 43),Z6334,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2890 u88 88),Z7544,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 Z795 16),Z4616,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1592,Z5467,Z1592,Z1592⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6594,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3209,(R Z7836 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,Z4930,Z1098,Z1098⟩,⟨Z1883,(R (R Z5780 u112 112) u124 124),Z1883,Z1883⟩,⟨Z2654,(R Z6908 u70 70),Z2654,Z2654⟩⟩,⟨⟨Z333,Z3854,Z333,Z333⟩,⟨Z1203,Z5032,Z1203,Z1203⟩,⟨Z2057,(R Z6078 u70 70),Z2057,Z2057⟩,⟨Z2807,Z7211,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z545 107),(R Z4234 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1403,Z5317,Z1403,Z1403⟩,⟨(R u107 Z2240 107),Z6382,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2991 90),(R Z7604 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4708 u112 112),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1615,Z5522,Z1615,Z1615⟩,⟨(R u49 Z2492 49),Z6690,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3262⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨Z1114,Z4948,Z1114,Z1114⟩,⟨Z1943,(R Z5831 u112 112),Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,Z3881,Z356,Z356⟩,⟨Z1219,(R Z5055 u124 124),Z1219,Z1219⟩,⟨Z2082,Z6160,Z2082,Z2082⟩,⟨Z2833,Z7405,Z2833,Z2833⟩⟩,⟨⟨(R u109 Z659 109),(R Z4402 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1506 93),Z5375,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2297 45),Z6426,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7672 u64 64) u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z971,(R Z4748 u124 124),Z971,Z971⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5573,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z6730 u64 64) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1014 u28 28),(R Z4821 u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1784,(R Z5700 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2557 113),(R Z6823 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z189,Z3760,Z189,Z189⟩,⟨Z1157,Z4977,Z1157,Z1157⟩,⟨(R Z1993 u70 70),Z5919,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2762,(R Z7005 u70 70),Z2762,Z2762⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4058,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5230 u112 112),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨Z2179,Z6300,Z2179,Z2179⟩,⟨Z2867,Z7474,Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4574,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1554 93),(R Z5410 u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2327 109),Z6498,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3184 u64 64),(R Z7786 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1067 u29 29),(R (R Z4895 u112 112) u124 124),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1856,Z5768,Z1856,Z1856⟩,⟨Z2626,Z6871,Z2626,Z2626⟩⟩,⟨⟨(R u14 Z267 14),Z3816,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1189,Z5017,Z1189,Z1189⟩,⟨Z2044,(R Z6042 u70 70),Z2044,Z2044⟩,⟨Z2781,(R Z7032 u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u90 Z495 90),(R Z4112 u124 124),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1371,Z5281,Z1371,Z1371⟩,⟨(R u107 Z2226 107),Z6342,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),(R Z7566 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4644,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1602 93),Z5471,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6600 u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3601,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,(R Z4934 u124 124),Z1102,Z1102⟩,⟨Z1887,Z5784,Z1887,Z1887⟩,⟨Z2666,(R Z6933 u70 70),Z2666,Z2666⟩⟩,⟨⟨Z340,Z3861,Z340,Z340⟩,⟨Z1207,Z5038,Z1207,Z1207⟩,⟨Z2063,(R Z6094 u70 70),Z2063,Z2063⟩,⟨Z2816,(R Z7229 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z557 107),(R Z4244 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 (R u90 Z1441 90) 92),Z5332,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u43 Z2244 43),Z6392,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3009 43),(R Z7653 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u90 Z923 90),Z4734,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1623,Z5543,Z1623,Z1623⟩,⟨(R u113 Z2506 113),Z6702,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3299⟩⟩,⟨⟨⟨Z164,Z3680,Z164,Z164⟩,⟨Z1130,Z4952,Z1130,Z1130⟩,⟨Z1962,(R (R Z5844 u112 112) u124 124),Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R Z6966 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z360,Z3885,Z360,Z360⟩,⟨Z1224,Z5196,Z1224,Z1224⟩,⟨Z2091,Z6182,Z2091,Z2091⟩,⟨Z2837,Z7419,Z2837,Z2837⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z4420,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨(R u93 Z1513 93),Z5381,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2307 45),Z6440,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3119 45),(R Z7678 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z984,Z4770,Z984,Z984⟩,⟨Z1754,(R Z5579 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z6747 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1023 92),Z4860,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u107 Z1815 107),Z5754,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2577 49),Z6833,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z193,Z3765,Z193,Z193⟩,⟨Z1164,Z4995,Z1164,Z1164⟩,⟨Z2006,Z5972,Z2006,Z2006⟩,⟨Z2769,(R Z7011 u70 70),Z2769,Z2769⟩⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,⟨(R u90 Z1343 90),Z5254,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2204,Z6314,Z2204,Z2204⟩,⟨Z2872,(R Z7506 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z784 16),Z4582,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1572,Z5421,Z1572,Z1572⟩,⟨(R u45 Z2331 45),Z6574,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3198,Z7791,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z4900,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,Z5772,Z1863,Z1863⟩,⟨Z2639,(R (R Z6889 u70 70) u88 88),Z2639,Z2639⟩⟩,⟨⟨Z320,Z3823,Z320,Z320⟩,⟨Z1193,Z5022,Z1193,Z1193⟩,⟨Z2049,(R Z6052 u70 70),Z2049,Z2049⟩,⟨Z2785,(R Z7112 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u90 Z505 90),Z4213,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1382 u28 28),Z5291,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2230 107),Z6352,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2949,(R Z7574 u88 88),Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4676 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1607,(R Z5489 u112 112),Z1607,Z1607⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6626 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1106,Z4938,Z1106,Z1106⟩,⟨(R u45 Z1892 45),Z5788,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2676 u124 124),(R Z6941 u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z346,Z3866,Z346,Z346⟩,⟨Z1211,Z5043,Z1211,Z1211⟩,⟨Z2067,Z6112,Z2067,Z2067⟩,⟨Z2820,(R (R Z7237 u64 64) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z576 16),Z4260,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 (R u90 Z1450 90) 92),Z5336,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u43 Z2248 43),(R Z6400 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3042 107),(R Z7657 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z932,Z4739,Z932,Z932⟩,⟨(R u16 Z1633 16),Z5547,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2511 113),(R Z6713 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨⟨Z173,Z3707,Z173,Z173⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4961 u112 112),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1967,(R (R Z5854 u112 112) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z365,Z3988,Z365,Z365⟩,⟨Z1254,Z5201,Z1254,Z1254⟩,⟨(R Z2100 u112 112),Z6198,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2841,(R Z7428 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u14 Z687 14) 16),Z4554,(R u16 (R u14 Z687 14) 16),(R u16 (R u14 Z687 14) 16)⟩,⟨(R u93 Z1517 93),Z5390,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2314 109),(R Z6458 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7684 u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z989,Z4780,Z989,Z989⟩,⟨Z1770,Z5666,Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R Z6781 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1030 92),Z4864,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u107 Z1828 107),(R Z5758 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),Z6852,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,(R Z4999 u124 124),Z1168,Z1168⟩,⟨Z2020,(R Z5984 u88 88),Z2020,Z2020⟩,⟨Z2773,(R Z7016 u70 70),Z2773,Z2773⟩⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5270,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u43 Z2211 43),Z6322,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2880,Z7535,Z2880,Z2880⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4592,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1582,(R Z5449 u112 112),Z1582,Z1582⟩,⟨(R u45 Z2335 45),Z6584,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3205,(R Z7796 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3557,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,Z4925,Z1091,Z1091⟩,⟨Z1876,(R Z5776 u124 124),Z1876,Z1876⟩,⟨Z2648,(R Z6902 u70 70),Z2648,Z2648⟩⟩,⟨⟨Z329,Z3829,Z329,Z329⟩,⟨(R Z1197 u88 88),Z5028,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2053,(R Z6066 u70 70),Z2053,Z2053⟩,⟨Z2796,(R Z7162 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u43 Z521 43),Z4220,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1388 92),(R (R Z5304 u112 112) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2236 107),Z6368,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2978,Z7600,Z2978,Z2978⟩⟩,⟨⟨Z899,(R (R Z4698 u112 112) u124 124),Z899,Z899⟩,⟨(R u93 Z1611 93),(R (R Z5500 u112 112) u124 124),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6650 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1110,Z4944,Z1110,Z1110⟩,⟨(R u109 Z1924 109),(R Z5823 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2680 u124 124),(R (R Z6947 u70 70) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z352,Z3875,Z352,Z352⟩,⟨Z1215,(R (R Z5048 u112 112) u124 124),Z1215,Z1215⟩,⟨Z2076,Z6134,Z2076,Z2076⟩,⟨Z2827,(R Z7286 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u92 Z611 92),Z4332,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z5358 u112 112),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u43 Z2252 43),Z6414,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3073 u64 64),(R Z7665 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z958,Z4744,Z958,Z958⟩,⟨(R u92 Z1664 92),(R Z5554 u112 112),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2515 113),(R Z6722 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3324⟩⟩,⟨⟨⟨Z179,Z3716,Z179,Z179⟩,⟨Z1149,Z4965,Z1149,Z1149⟩,⟨Z1975,(R (R Z5863 u112 112) u124 124),Z1975,Z1975⟩,⟨Z2746,(R (R Z6976 u70 70) u88 88),Z2746,Z2746⟩⟩,⟨⟨Z369,Z4011,Z369,Z369⟩,⟨(R u93 (R u90 Z1281 90) 93),(R Z5205 u124 124),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6214,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,(R Z7432 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z750,Z4562,Z750,Z750⟩,⟨(R u14 Z1535 14),Z5397,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u109 Z2319 109),(R Z6476 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7772,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z995,(R Z4794 u112 112),Z995,Z995⟩,⟨Z1775,Z5671,Z1775,Z1775⟩,⟨(R u113 Z2549 113),(R Z6794 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1005,(R Z4808 u112 112),Z1005,Z1005⟩,⟨Z1780,(R Z5693 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2554 113),Z6812,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z186,Z3756,Z186,Z186⟩,⟨Z1154,(R Z4974 u112 112),Z1154,Z1154⟩,⟨Z1990,(R Z5868 u112 112),Z1990,Z1990⟩,⟨Z2756,(R Z7002 u70 70),Z2756,Z2756⟩⟩,⟨⟨Z386,(R Z4032 u112 112),Z386,Z386⟩,⟨(R u92 (R u90 Z1334 90) 92),Z5223,(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨Z2176,Z6294,Z2176,Z2176⟩,⟨(R Z2864 u64 64),Z7457,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4570 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1549 93),Z5404,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2324 109),(R Z6488 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3180 u64 64),(R Z7781 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1063 u29 29),(R Z4884 u112 112),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1849,(R Z5763 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z6868 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3810,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1186,Z5014,Z1186,Z1186⟩,⟨Z2032,(R Z6026 u64 64),Z2032,Z2032⟩,⟨Z2778,(R (R Z7026 u64 64) u70 70),Z2778,Z2778⟩⟩,⟨⟨(R Z483 u26 26),(R Z4102 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1353 90),Z5275,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2223 43),Z6336,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2891 u88 88),(R Z7545 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 Z796 16),Z4624,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1599 93),(R Z5468 u112 112),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2360 109),(R Z6597 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3210,(R Z7841 u64 64),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3575,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1099,Z4931,Z1099,Z1099⟩,⟨Z1884,(R Z5781 u112 112),Z1884,Z1884⟩,⟨Z2660,(R Z6913 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨Z1204,Z5035,Z1204,Z1204⟩,⟨Z2060,(R Z6082 u70 70),Z2060,Z2060⟩,⟨Z2810,(R Z7214 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u107 Z547 107),(R Z4235 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1404,(R Z5322 u112 112),Z1404,Z1404⟩,⟨(R u107 Z2241 107),Z6384,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2992 90),(R Z7635 u88 88),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z908 u26 26),Z4716,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1616,Z5526,Z1616,Z1616⟩,⟨(R u49 Z2495 49),Z6694,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3263⟩⟩,⟨⟨⟨Z160,Z3654,Z160,Z160⟩,⟨Z1115,(R Z4949 u124 124),Z1115,Z1115⟩,⟨Z1955,(R Z5838 u112 112),Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R (R Z6959 u70 70) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z357,Z3882,Z357,Z357⟩,⟨Z1220,Z5056,Z1220,Z1220⟩,⟨Z2085,Z6174,Z2085,Z2085⟩,⟨Z2834,Z7406,Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4404 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1507 93),(R Z5377 u112 112),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2299 45),Z6430,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7673 u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z979,Z4749,Z979,Z979⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5576,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6736 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1017 92),Z4839,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u43 Z1789 43),(R Z5701 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z6824 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,Z3761,Z190,Z190⟩,⟨Z1158,Z4978,Z1158,Z1158⟩,⟨(R Z1994 u70 70),Z5960,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2763,(R Z7006 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4060,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u90 Z1338 90),Z5233,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2201,(R Z6302 u88 88),Z2201,Z2201⟩,⟨Z2868,Z7493,Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4576,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u90 Z1558 90),(R Z5411 u112 112),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2328 109),Z6502,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3186,Z7787,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R Z4896 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R Z5769 u112 112),Z1858,Z1858⟩,⟨Z2628,Z6872,Z2628,Z2628⟩⟩,⟨⟨Z270,Z3817,Z270,Z270⟩,⟨Z1190,(R Z5018 u124 124),Z1190,Z1190⟩,⟨Z2046,(R Z6044 u70 70),Z2046,Z2046⟩,⟨Z2782,(R (R Z7033 u64 64) u70 70),Z2782,Z2782⟩⟩,⟨⟨(R u90 Z499 90),Z4120,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1377,(R Z5282 u124 124),Z1377,Z1377⟩,⟨(R u107 Z2227 107),(R Z6346 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2924 113),(R Z7569 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4648,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1603,Z5472,Z1603,Z1603⟩,⟨Z2382,Z6612,Z2382,Z2382⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3602,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1103,Z4935,Z1103,Z1103⟩,⟨Z1888,Z5785,Z1888,Z1888⟩,⟨Z2667,(R (R Z6934 u70 70) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z341,Z3862,Z341,Z341⟩,⟨Z1208,Z5040,Z1208,Z1208⟩,⟨Z2064,(R (R Z6098 u64 64) u70 70),Z2064,Z2064⟩,⟨Z2817,(R Z7230 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u107 Z558 107),Z4246,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 (R u90 Z1442 90) 92),Z5333,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u43 Z2245 43),Z6394,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3018 43),(R Z7654 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u90 Z924 90),Z4735,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1625,Z5544,Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R Z6706 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3305⟩⟩,⟨⟨⟨Z166,Z3683,Z166,Z166⟩,⟨(R (R Z1142 u70 70) u88 88),Z4954,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1964,(R Z5845 u112 112),Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z6967 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3886,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1225,Z5198,Z1225,Z1225⟩,⟨Z2094,(R Z6186 u88 88),Z2094,Z2094⟩,⟨Z2838,(R Z7422 u64 64),Z2838,Z2838⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4476,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1514 93),Z5382,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2309 45),Z6442,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3134 109),(R Z7680 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z985,Z4774,Z985,Z985⟩,⟨Z1755,(R Z5580 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6758,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1024 92),Z4861,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u107 Z1818 107),Z5755,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2578 49),Z6849,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1165,Z4996,Z1165,Z1165⟩,⟨Z2015,Z5974,Z2015,Z2015⟩,⟨Z2770,(R Z7012 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),Z4076,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1344 90) 92),Z5256,(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨Z2205,Z6316,Z2205,Z2205⟩,⟨Z2874,(R Z7507 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z787 16),Z4584,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1577,(R Z5426 u112 112),Z1577,Z1577⟩,⟨(R u45 Z2332 45),Z6576,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3199,Z7792,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z4921,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,Z5773,Z1867,Z1867⟩,⟨Z2645,(R Z6892 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z321,Z3826,Z321,Z321⟩,⟨Z1194,(R Z5024 u112 112),Z1194,Z1194⟩,⟨Z2050,(R (R Z6054 u70 70) u88 88),Z2050,Z2050⟩,⟨Z2786,(R (R Z7117 u64 64) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z507 u78 78),Z4214,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1383 u28 28),(R Z5293 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2232 107),(R Z6354 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,(R Z7576 u88 88),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4680,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1608,(R Z5494 u112 112),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6628 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,Z4940,Z1107,Z1107⟩,⟨(R u45 Z1898 45),(R Z5791 u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2677,(R Z6942 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z347,Z3868,Z347,Z347⟩,⟨Z1212,(R Z5044 u124 124),Z1212,Z1212⟩,⟨Z2069,Z6116,Z2069,Z2069⟩,⟨Z2821,Z7261,Z2821,Z2821⟩⟩,⟨⟨(R Z589 u28 28),(R Z4294 u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 (R u90 Z1451 90) 92),(R Z5337 u124 124),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u43 Z2249 43),(R Z6402 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3044 107),(R Z7658 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z936,Z4741,Z936,Z936⟩,⟨(R u16 Z1639 16),(R Z5548 u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2512 113),(R Z6717 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨⟨Z174,Z3708,Z174,Z174⟩,⟨(R Z1146 u70 70),Z4962,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1969,(R Z5855 u112 112),Z1969,Z1969⟩,⟨Z2731,(R (R Z6971 u70 70) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z366,Z3996,Z366,Z366⟩,⟨(R (R Z1276 u26 26) u29 29),Z5202,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R Z2101 u112 112),Z6202,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2844,(R Z7429 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u14 Z688 14),Z4556,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u93 Z1518 93),Z5391,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2315 109),(R Z6460 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3143 109),(R (R Z7686 u64 64) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z990,Z4785,Z990,Z990⟩,⟨Z1771,(R Z5667 u112 112),Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z6784,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3512,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R Z4865 u124 124),Z1031,Z1031⟩,⟨Z1837,Z5759,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z6855 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,Z5000,Z1172,Z1172⟩,⟨Z2021,Z5994,Z2021,Z2021⟩,⟨Z2774,(R Z7018 u70 70),Z2774,Z2774⟩⟩,⟨⟨(R u14 Z460 14),Z4094,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5271,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u43 Z2212 43),Z6326,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2883,(R Z7538 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4596,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1589,Z5464,Z1589,Z1589⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6586,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3206,(R Z7802 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z4927,Z1095,Z1095⟩,⟨Z1879,Z5777,Z1879,Z1879⟩,⟨Z2650,(R Z6903 u70 70),Z2650,Z2650⟩⟩,⟨⟨Z330,Z3830,Z330,Z330⟩,⟨(R Z1198 u88 88),Z5029,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2054,(R Z6068 u70 70),Z2054,Z2054⟩,⟨Z2797,Z7193,Z2797,Z2797⟩⟩,⟨⟨(R u43 Z522 43),Z4224,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1391 92),(R Z5305 u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2237 107),Z6372,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2979 90),Z7601,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4700 u112 112) u124 124),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u93 Z1612 93),(R Z5501 u112 112),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R Z2456 u64 64),(R Z6670 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,Z4945,Z1111,Z1111⟩,⟨(R u109 Z1925 109),(R Z5828 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),(R Z6950 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,Z3876,Z353,Z353⟩,⟨Z1216,(R Z5049 u112 112),Z1216,Z1216⟩,⟨Z2078,Z6136,Z2078,Z2078⟩,⟨Z2828,(R Z7399 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z613 u80 80),Z4382,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1494 93),Z5362,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2270 107),Z6416,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7667 u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z959,Z4745,Z959,Z959⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5561 u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6725 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3325⟩⟩,⟨⟨⟨Z180,Z3718,Z180,Z180⟩,⟨Z1150,Z4967,Z1150,Z1150⟩,⟨Z1980,(R Z5864 u112 112),Z1980,Z1980⟩,⟨Z2748,(R (R Z6977 u70 70) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u16 Z370 16),Z4012,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u90 Z1283 90),Z5207,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6218,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R (R Z7433 u64 64) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z761,Z4564,Z761,Z761⟩,⟨(R u14 Z1539 14),(R Z5398 u112 112),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u109 Z2320 109),(R Z6478 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7775 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z996,Z4795,Z996,Z996⟩,⟨Z1776,Z5672,Z1776,Z1776⟩,⟨(R u113 Z2550 113),Z6800,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1008,Z4809,Z1008,Z1008⟩,⟨Z1781,(R Z5698 u112 112),Z1781,Z1781⟩,⟨(R u113 Z2555 113),(R Z6820 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z187,Z3758,Z187,Z187⟩,⟨Z1155,Z4975,Z1155,Z1155⟩,⟨(R Z1991 u70 70),Z5898,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2757,(R Z7003 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4054,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z5225,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨Z2177,Z6296,Z2177,Z2177⟩,⟨(R Z2865 u64 64),Z7459,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4571 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 (R u90 Z1550 90) 93),(R Z5408 u112 112),(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u109 Z2325 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),Z7782,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1064 u29 29),(R Z4889 u112 112),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1850,Z5764,Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6869,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3811,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1187,Z5015,Z1187,Z1187⟩,⟨Z2038,(R Z6028 u64 64),Z2038,Z2038⟩,⟨Z2779,(R Z7027 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u90 Z488 90),(R Z4104 u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1358 90),Z5276,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2224 43),Z6338,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2892 u88 88),Z7552,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z797 16),Z4628,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1600 93),Z5469,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 Z2361 109),(R Z6598 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,(R Z7845 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3577,Z88,Z88⟩,⟨Z1100,(R Z4932 u112 112),Z1100,Z1100⟩,⟨Z1885,(R Z5782 u112 112),Z1885,Z1885⟩,⟨Z2661,(R Z6914 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z335,Z3859,Z335,Z335⟩,⟨Z1205,Z5036,Z1205,Z1205⟩,⟨Z2061,(R Z6086 u70 70),Z2061,Z2061⟩,⟨Z2813,(R Z7215 u88 88),Z2813,Z2813⟩⟩,⟨⟨(R u107 Z551 107),(R Z4236 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,Z5328,Z1412,Z1412⟩,⟨Z2242,Z6386,Z2242,Z2242⟩,⟨(R Z2993 u124 124),(R Z7638 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u90 Z920 90),Z4720,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1617,(R Z5527 u112 112),Z1617,Z1617⟩,⟨(R u49 Z2499 49),(R Z6698 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3292⟩⟩,⟨⟨⟨Z161,Z3656,Z161,Z161⟩,⟨Z1119,Z4950,Z1119,Z1119⟩,⟨Z1956,Z5839,Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R Z6962 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3883,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1222,Z5193,Z1222,Z1222⟩,⟨Z2087,Z6178,Z2087,Z2087⟩,⟨Z2835,(R Z7411 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4408,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1509 93),Z5378,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2300 45),Z6434,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3108 45),(R Z7674 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z980,Z4750,Z980,Z980⟩,⟨Z1731,(R Z5577 u112 112),Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z6739,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R Z4844 u112 112),Z1018,Z1018⟩,⟨(R u43 Z1792 43),Z5707,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2575,(R Z6825 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z191,Z3762,Z191,Z191⟩,⟨Z1160,Z4992,Z1160,Z1160⟩,⟨(R Z1995 u70 70),Z5962,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2764,(R Z7007 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4064,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u90 Z1341 90),Z5248,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2202,(R Z6304 u88 88),Z2202,Z2202⟩,⟨Z2869,(R Z7503 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4578 u124 124),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1560,(R Z5412 u124 124),Z1560,Z1560⟩,⟨Z2329,Z6570,Z2329,Z2329⟩,⟨Z3195,Z7788,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1071,(R Z4897 u112 112),Z1071,Z1071⟩,⟨Z1861,Z5770,Z1861,Z1861⟩,⟨Z2633,(R Z6873 u64 64),Z2633,Z2633⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨Z1191,Z5019,Z1191,Z1191⟩,⟨Z2047,(R Z6046 u70 70),Z2047,Z2047⟩,⟨Z2783,(R (R Z7035 u64 64) u70 70),Z2783,Z2783⟩⟩,⟨⟨Z500,Z4192,Z500,Z500⟩,⟨Z1378,Z5286,Z1378,Z1378⟩,⟨(R u107 Z2228 107),(R Z6348 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R Z7571 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4654 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1605,(R Z5483 u112 112),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6620,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1104,Z4936,Z1104,Z1104⟩,⟨Z1889,(R Z5786 u124 124),Z1889,Z1889⟩,⟨Z2673,(R Z6937 u70 70),Z2673,Z2673⟩⟩,⟨⟨Z343,Z3863,Z343,Z343⟩,⟨Z1209,Z5041,Z1209,Z1209⟩,⟨Z2065,Z6102,Z2065,Z2065⟩,⟨Z2818,(R Z7233 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z559,Z4248,Z559,Z559⟩,⟨(R u92 Z1444 92),Z5334,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2246 43),Z6396,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3037 107),(R Z7655 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u90 Z926 90),Z4736,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1627,Z5545,Z1627,Z1627⟩,⟨(R u113 Z2508 113),(R Z6710 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨Z167,Z3684,Z167,Z167⟩,⟨(R Z1143 u88 88),Z4956,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1965,(R Z5846 u112 112),Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z6968 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,Z3976,Z363,Z363⟩,⟨Z1226,Z5199,Z1226,Z1226⟩,⟨(R Z2096 u112 112),(R Z6188 u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2839,(R Z7425 u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z4496 u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u93 Z1515 93),(R Z5385 u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2312 45),(R Z6446 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3137 109),(R (R Z7681 u64 64) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z986,Z4778,Z986,Z986⟩,⟨Z1756,Z5663,Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z6763 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,Z4862,Z1025,Z1025⟩,⟨(R u107 Z1819 107),(R Z5756 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),Z6850,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3769,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1166,(R Z4997 u112 112),Z1166,Z1166⟩,⟨Z2017,Z5976,Z2017,Z2017⟩,⟨Z2771,(R Z7013 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z420 1),Z4082,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u92 (R u90 Z1345 90) 92),Z5268,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨Z2206,Z6318,Z2206,Z2206⟩,⟨Z2877,(R (R Z7511 u64 64) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4586,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1579,Z5427,Z1579,Z1579⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6578,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3201,(R Z7793 u64 64),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z4922,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1869,(R Z5774 u112 112),Z1869,Z1869⟩,⟨Z2646,(R Z6895 u70 70),Z2646,Z2646⟩⟩,⟨⟨Z323,Z3827,Z323,Z323⟩,⟨(R Z1195 u88 88),Z5025,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2051,(R (R Z6056 u70 70) u88 88),Z2051,Z2051⟩,⟨Z2787,Z7141,Z2787,Z2787⟩⟩,⟨⟨Z512,Z4215,Z512,Z512⟩,⟨(R Z1384 u28 28),(R Z5298 u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6356 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2960,(R (R Z7577 u64 64) u88 88),Z2960,Z2960⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4692,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1609 93),Z5495,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6638,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,Z4942,Z1108,Z1108⟩,⟨(R u45 Z1899 45),(R Z5797 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2678 u124 124),(R Z6944 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z348,Z3873,Z348,Z348⟩,⟨Z1213,Z5046,Z1213,Z1213⟩,⟨Z2074,Z6118,Z2074,Z2074⟩,⟨Z2822,(R Z7264 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u92 Z599 92),(R Z4296 u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1453 90) 92),Z5339,(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u43 Z2250 43),(R Z6404 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3045 107),(R (R Z7659 u64 64) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z941,Z4742,Z941,Z941⟩,⟨(R (R Z1647 u28 28) u64 64),Z5549,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6718 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨⟨Z176,Z3713,Z176,Z176⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4963 u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1970,(R Z5856 u112 112),Z1970,Z1970⟩,⟨Z2734,(R (R Z6973 u70 70) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z367 16),Z4009,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1278 u26 26),(R Z5203 u112 112),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2102,Z6206,Z2102,Z2102⟩,⟨Z2847,(R Z7430 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z724,Z4558,Z724,Z724⟩,⟨Z1519,(R Z5392 u112 112),Z1519,Z1519⟩,⟨(R u109 Z2316 109),(R Z6464 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3145 109),(R (R Z7687 u64 64) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z992,Z4787,Z992,Z992⟩,⟨Z1772,Z5668,Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z6787,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3517,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1035 92),Z4866,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1840,Z5760,Z1840,Z1840⟩,⟨(R u113 Z2604 113),Z6857,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3795,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1173,Z5001,Z1173,Z1173⟩,⟨Z2022,Z5996,Z2022,Z2022⟩,⟨Z2775,(R (R Z7021 u64 64) u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u14 Z466 14),Z4096,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z5272 u112 112),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u43 Z2213 43),Z6330,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u88 88),Z7542,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4600,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1590,Z5465,Z1590,Z1590⟩,⟨(R u45 Z2337 45),Z6588,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3207,(R Z7807 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1096,Z4928,Z1096,Z1096⟩,⟨Z1880,Z5778,Z1880,Z1880⟩,⟨Z2651,(R Z6904 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z331,Z3847,Z331,Z331⟩,⟨(R Z1199 u88 88),Z5030,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2055,(R Z6072 u70 70),Z2055,Z2055⟩,⟨Z2802,Z7206,Z2802,Z2802⟩⟩,⟨⟨(R u43 Z531 43),Z4228,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1394 92),(R Z5306 u112 112),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2238 107),Z6374,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2989,Z7602,Z2989,Z2989⟩⟩,⟨⟨(R Z905 u26 26),(R Z4704 u112 112),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u93 Z1613 93),(R Z5502 u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u49 Z2490 49),Z6678,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1112,Z4946,Z1112,Z1112⟩,⟨(R u109 Z1931 109),(R (R Z5829 u112 112) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R Z6954 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨Z1217,(R Z5050 u112 112),Z1217,Z1217⟩,⟨Z2079,Z6140,Z2079,Z2079⟩,⟨Z2830,Z7402,Z2830,Z2830⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4384,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1497 93),Z5373,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2272 107),Z6418,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7668 u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z960,(R Z4746 u112 112),Z960,Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5566,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6726 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3326⟩⟩,⟨⟨⟨Z182,Z3719,Z182,Z182⟩,⟨Z1151,Z4969,Z1151,Z1151⟩,⟨Z1981,(R Z5865 u112 112),Z1981,Z1981⟩,⟨Z2749,(R (R Z6978 u70 70) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u16 Z371 16),(R Z4029 u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5212,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6222,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,Z7453,Z2856,Z2856⟩⟩,⟨⟨Z764,Z4566,Z764,Z764⟩,⟨(R (R Z1541 u26 26) u29 29),Z5399,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u109 Z2321 109),(R Z6480 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z7776,Z3158,Z3158⟩⟩,⟨⟨Z999,(R Z4796 u124 124),Z999,Z999⟩,⟨Z1777,Z5680,Z1777,Z1777⟩,⟨(R u113 Z2551 113),Z6801,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28395 ok28395)
