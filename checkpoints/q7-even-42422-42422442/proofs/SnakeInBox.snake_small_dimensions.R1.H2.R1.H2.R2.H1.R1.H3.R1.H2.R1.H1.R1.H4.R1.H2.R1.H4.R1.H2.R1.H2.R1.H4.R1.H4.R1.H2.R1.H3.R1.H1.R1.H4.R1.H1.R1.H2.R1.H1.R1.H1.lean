import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s24417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 116561655005256) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047669808) (lf 129754318340146) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852630117)) (node (node (lf 110511187435657) (lf 3342701) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685025453) (lf 14161477688) (lf 12685025453) (lf 12685025453)) (node (lf 7969930299079227113608) (lf 8560118002699601379364) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315693613)) (node (node (lf 114910844559497) (lf 8855364976076177129488) (lf 114910844559497) (lf 114910844559497)) (node (lf 1378133375436873746) (lf 7231862342004387381256) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 132506252353681) (lf 8707800048277673082928) (lf 132506252353681) (lf 132506252353681)) (lf 1990771)) (node (node (lf 12550660251) (lf 8855337962174994251806) (lf 12550660251) (lf 12550660251)) (node (lf 67624059232299) (lf 97866467393556) (lf 67624059232299) (lf 67624059232299)) (lf 679963) (lf 141304291786944))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 97318121808009) (lf 2080894) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 134153036005436) (lf 1613893) (lf 1613893)) (lf 9003074085041038983332)) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 12819194023) (lf 1062965521542905892) (lf 12819194023) (lf 12819194023)) (node (lf 12249124504285802479684) (lf 8560054953404329705510) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 16175194343)) (node (node (lf 14295408787) (lf 7379472332187444281368) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 8560081958509419560968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 7674701319752812838968) (lf 134704470204565) (lf 134704470204565)) (lf 16443539668)) (node (node (lf 999886538786652302) (lf 1376296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738222026797) (lf 107763145932836) (lf 35738222026797) (lf 35738222026797)) (lf 1663131) (lf 3227913))) (node (node (node (lf 4764803079) (lf 3408207) (lf 4764803079) (lf 4764803079)) (node (lf 1342104577746755594) (lf 109964048269376) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 13893181639) (lf 129757942218856) (lf 13893181639) (lf 13893181639)) (lf 7584161895)) (node (node (lf 87420906365067) (lf 83572547584016) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 1062965523287736382) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 8560081977201117233194) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856716849)) (node (node (lf 12282159251) (lf 116558433779736) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 81373390077966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 8781713133058793504830) (lf 1777863) (lf 1777863)) (lf 1693417238545760312)) (node (node (lf 125355601207428) (lf 123156577386536) (lf 125355601207428) (lf 125355601207428)) (node (lf 34638576148511) (lf 129753513033766) (lf 34638576148511) (lf 34638576148511)) (lf 1826975) (lf 3424537))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416811) (lf 14161084424) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485861384) (lf 8781397866791225835556) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1080992018976014504)) (node (node (lf 44531361898505) (lf 116557896908816) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686289) (lf 101164197019656) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 7674674293757002055728) (lf 5436416017) (lf 5436416017)) (lf 132507191877809)) (node (node (lf 119309428007049) (lf 113260301500446) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 17181032462) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288921) (lf 1153052362060709992) (lf 6510288921) (lf 6510288921)) (lf 141304358985967)) (node (node (lf 1035927981128999046) (lf 1490998) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 140200551866551) (lf 97868346441776) (lf 140200551866551) (lf 140200551866551)) (lf 876647) (lf 3162407)))) (node (node (node (node (lf 1161938600137375748) (lf 3178813) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57727649128457) (lf 139651399532616) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691389105) (lf 107764488110136) (lf 106115691389105) (lf 106115691389105)) (lf 7852564517)) (node (node (lf 7379382255801213173892) (lf 3375473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218149) (lf 14161674320) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443753096) (lf 1153024869706203172) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 131957302051044)) (node (node (lf 10134659219) (lf 123154966773776) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 6494001586253917896712) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080987069898621072) (lf 8781695110963702595632) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 16443662515)) (node (node (lf 1548443) (lf 123155906297886) (lf 1548443) (lf 1548443)) (node (lf 138001528627387) (lf 127553281785876) (lf 138001528627387) (lf 138001528627387)) (lf 104576584825608356753915930) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 9371783759039157452854) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377215173) (lf 129755123646526) (lf 125908377215173) (lf 125908377215173)) (lf 7047274535)) (node (node (lf 11611021451) (lf 3219847) (lf 11611021451) (lf 11611021451)) (node (lf 16040583339) (lf 950367285326413872) (lf 16040583339) (lf 16040583339)) (node (lf 1495254456089575492) (lf 6936804525309719674918) (lf 1495254456089575492) (lf 1495254456089575492)) (lf 17114718443)) (node (node (lf 14295408773) (lf 109961363914776) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 7231952413996934955016) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 8560226100085774745656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523800631)) (node (node (lf 8191210140077751713934) (lf 102265856147496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 130852890460196) (lf 106115557187757) (lf 106115557187757)) (lf 794717) (lf 3293455))) (node (node (node (lf 10134560903) (lf 3539279) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966965346314) (lf 116561655005256) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 15503777927) (lf 130857722298476) (lf 15503777927) (lf 15503777927)) (lf 62129453998121)) (node (node (lf 10671497359) (lf 7600815242275805528080) (lf 10671497359) (lf 10671497359)) (node (lf 35737416605713) (lf 140751447679056) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 6936804527508742930474) (lf 1712209) (lf 1712209)) (lf 62129454063665)) (node (node (lf 6715326495144419672198) (lf 92369580261406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 93468018163726) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 8707800059272789360708) (lf 1728663) (lf 1728663)) (lf 17114816755)) (node (node (lf 1324114369164148775) (lf 1409068) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 106115691405495) (lf 96768432144426) (lf 106115691405495) (lf 106115691405495)) (lf 1585320401457348696) (lf 3359007))) (node (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350181) (lf 14161182740) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035271) (lf 7010528450110397169700) (lf 128107132035271) (lf 128107132035271)) (lf 16040960235)) (node (node (lf 10035389090457605750792) (lf 139647641436176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16174686377) (lf 114358336749576) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192777) (lf 7674692308155511570480) (lf 62128917192777) (lf 62128917192777)) (lf 141303419347153)) (node (node (lf 972878684850667656) (lf 6863008537417445982238) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532897448) (lf 8560054940210190172174) (lf 105565532897448) (lf 105565532897448)) (lf 15101272277) (lf 140204578889967)) (node (node (lf 22542605918217) (lf 113262180548666) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292319) (lf 107763951239216) (lf 12819292319) (lf 12819292319)) (lf 1892581) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 139651802185806) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728441) (lf 130854232637496) (lf 141300197728441) (lf 141300197728441)) (lf 15638241477)) (node (node (lf 7379454317793767399556) (lf 3506545) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879669903) (lf 15839420524) (lf 11879669903) (lf 11879669903)) (node (lf 614411) (lf 7674728330355460833316) (lf 614411) (lf 614411)) (lf 130307833233580)) (node (node (lf 1220629) (lf 86871619387416) (lf 1220629) (lf 1220629)) (node (lf 133053390700723) (lf 8560036922513145774088) (lf 133053390700723) (lf 133053390700723)) (node (lf 1728659) (lf 1153052358302613552) (lf 1728659) (lf 1728659)) (lf 2007157)) (node (node (lf 120958896783508) (lf 100066832859176) (lf 120958896783508) (lf 120958896783508)) (node (lf 138001528610987) (lf 8707908119275567382548) (lf 138001528610987) (lf 138001528610987)) (lf 1810587) (lf 3293443))) (node (node (node (lf 1351813) (lf 3375433) (lf 1351813) (lf 1351813)) (node (lf 128105521160329) (lf 131953610063926) (lf 128105521160329) (lf 128105521160329)) (node (lf 116561655931012) (lf 129755526299716) (lf 116561655931012) (lf 116561655931012)) (lf 15638257863)) (node (node (lf 1417361) (lf 3408255) (lf 1417361) (lf 1417361)) (node (lf 16040386703) (lf 1071972721602969648) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465414) (lf 8560145025396877279270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718415)) (node (node (lf 3691192343) (lf 139648178307096) (lf 3691192343) (lf 3691192343)) (node (lf 135802505339063) (lf 8560145008904202862600) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 8781587031169715273788) (lf 729111) (lf 729111)) (lf 17114783927)) (node (node (lf 10773348923201055662084) (lf 8265006128515753967656) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 105565801365676) (lf 96768163708966) (lf 105565801365676) (lf 105565801365676)) (lf 1810645) (lf 3440913))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431499) (lf 116562057658446) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259986953) (lf 17181868148) (lf 57729259986953) (lf 57729259986953)) (lf 132506789388489)) (node (node (lf 13892706443) (lf 92368640737296) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446953) (lf 1071986467847127148) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465169) (lf 1153024870108856362) (lf 5436465169) (lf 5436465169)) (lf 13577312604388730732592)) (node (node (lf 10330573028832560988180) (lf 8264898036627138740254) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772715033) (lf 103363622961166) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 1153051260133146692) (lf 2023575) (lf 2023575)) (lf 16846250171)) (node (node (lf 12282306727) (lf 113261241024556) (lf 12282306727) (lf 12282306727)) (node (lf 12953575607) (lf 104465013653546) (lf 12953575607) (lf 12953575607)) (lf 9445746397716005191888) (lf 3490079))) (node (node (node (lf 92919001325703) (lf 3195235) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879686315) (lf 14161330214) (lf 11879686315) (lf 11879686315)) (node (lf 128107132035269) (lf 6789194542823244169252) (lf 128107132035269) (lf 128107132035269)) (lf 16846282987)) (node (node (lf 9731956873) (lf 7600923328666862616592) (lf 9731956873) (lf 9731956873)) (node (lf 132503030833321) (lf 134149546344456) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085573321) (lf 1153024870511509552) (lf 123709085573321) (lf 123709085573321)) (lf 141303419314353)) (node (node (lf 2080595979) (lf 7822257243650597011486) (lf 2080595979) (lf 2080595979)) (node (lf 105565532782744) (lf 9002947934765865107470) (lf 105565532782744) (lf 105565532782744)) (lf 15101272217) (lf 9445881521099197104318)) (node (node (lf 57727649128487) (lf 1523770) (lf 57727649128487) (lf 57727649128487)) (node (lf 9371810785588751548574) (lf 130853695766576) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1990887) (lf 3326251)))) (node (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 139652204838996) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151800) (lf 114361826410556) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906676901)) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 16040468647) (lf 2097235) (lf 16040468647) (lf 16040468647)) (node (lf 128656686538890) (lf 8707908128071660404772) (lf 128656686538890) (lf 128656686538890)) (lf 69826438324303)) (node (node (lf 10182981044251920580612) (lf 92369177608216) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 1153014972222357512) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 8707908135768241799218) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134706416615636)) (node (node (lf 10551960982613777399822) (lf 113260972589096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150620029082) (lf 97867541135396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1728715) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 113262180548666) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630279) (lf 129756331606096) (lf 1630279) (lf 1630279)) (lf 16577781927)) (node (node (lf 17043571204107) (lf 6346364587667236257808) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071953479747289230) (lf 950373883201585212) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967755) (lf 8707908129171172032550) (lf 131405666967755) (lf 131405666967755)) (lf 62129856946257)) (node (node (lf 10671562903) (lf 7822320290746845429784) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841239) (lf 8707908112678497615880) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 1153035866567475262) (lf 974871) (lf 974871)) (lf 7852597305)) (node (node (lf 125905692598437) (lf 109962437656616) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956091) (lf 104464745218086) (lf 69823350956091) (lf 69823350956091)) (lf 778271) (lf 3277077))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944578930204810) (lf 139651802185806) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 57729796874249) (lf 6936723459416915230756) (lf 57729796874249) (lf 57729796874249)) (lf 1080992019110461608)) (node (node (lf 13892837519) (lf 100065222246416) (lf 13892837519) (lf 13892837519)) (node (lf 11216124826914660876304) (lf 91268592222216) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412305) (lf 1153035865225297962) (lf 53331750412305) (lf 53331750412305)) (lf 141303419363561)) (node (node (lf 84122774184073) (lf 100066161770526) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 127552879132686) (lf 4362543145) (lf 4362543145)) (node (lf 5973385289) (lf 8781713142954398154832) (lf 5973385289) (lf 5973385289)) (lf 14093884496544902398014)) (node (node (lf 127004935774343) (lf 105565330604086) (lf 127004935774343) (lf 127004935774343)) (node (lf 17114341567) (lf 129753781469226) (lf 17114341567) (lf 17114341567)) (lf 1153045214564909264) (lf 3227941))) (node (node (node (lf 92918464454789) (lf 3309929) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906218155) (lf 14161412144) (lf 15906218155) (lf 15906218155)) (node (lf 128107668971721) (lf 8707655926492527198244) (lf 128107668971721) (lf 128107668971721)) (lf 15772246187)) (node (node (lf 114910844559503) (lf 8265042144118633463824) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607913) (lf 6493992579054663139336) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085573265) (lf 1153025970023153712) (lf 123709085573265) (lf 123709085573265)) (lf 9445818464107210014896)) (node (node (lf 1269899) (lf 105563719991326) (lf 1269899) (lf 1269899)) (node (lf 33539064487979) (lf 90169885884436) (lf 33539064487979) (lf 33539064487979)) (lf 1007709) (lf 141304358904001)) (node (node (lf 31339370061861) (lf 123158187999296) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356228145) (lf 103366038880306) (lf 35738356228145) (lf 35738356228145)) (lf 7315726437) (lf 3195187))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 123158724870216) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187618913452080) (lf 130853829984306) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7315693637)) (node (node (lf 110512261177481) (lf 3162479) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812916909) (lf 14966784056) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560226109437932765320) (lf 8707691955289546227748) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13429734148749317144620)) (node (node (lf 936845489248256136) (lf 113259361976336) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1378164161762451474) (lf 8560027915313891016712) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1008921229322158224) (lf 8781587024572645507120) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 7852679219)) (node (node (lf 12550627475) (lf 8855364983772758523934) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 103364025614356) (lf 34638576115755) (lf 34638576115755)) (lf 1007691) (lf 141304291655872))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289445) (lf 7084387493895012302902) (lf 128104984289445) (lf 128104984289445)) (node (lf 5704851525) (lf 17181409340) (lf 5704851525) (lf 5704851525)) (lf 1892455)) (node (node (lf 11476885643) (lf 3473785) (lf 11476885643) (lf 11476885643)) (node (lf 11476983951) (lf 950356289538883622) (lf 11476983951) (lf 11476983951)) (node (lf 1495245659191197764) (lf 1153014974235623462) (lf 1495245659191197764) (lf 1495245659191197764)) (lf 140203907735759)) (node (node (lf 10268876933) (lf 94568200896536) (lf 10268876933) (lf 10268876933)) (node (lf 93696104703966975552176150) (lf 1153018270757289992) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 8560145035292481929272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023543)) (node (node (lf 999903581552459926) (lf 139649252048936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 173727132655674) (lf 114360215797796) (lf 173727132655674) (lf 173727132655674)) (lf 2056347) (lf 3293449))) (node (node (node (lf 2617368583) (lf 3440975) (lf 2617368583) (lf 2617368583)) (node (lf 1342130966965354539) (lf 8855365006862502707272) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 15503794375) (lf 130857453863016) (lf 15503794375) (lf 15503794375)) (lf 7047274569)) (node (node (lf 9731956875) (lf 86871082516496) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605737) (lf 1071972722542493758) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297806) (lf 8707655929791062081578) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129722695761)) (node (node (lf 10671546503) (lf 123155503644696) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925142) (lf 7674512145478718750734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 9003074061943710777406) (lf 2023641) (lf 2023641)) (lf 2056315)) (node (node (lf 125355869642884) (lf 131952670539816) (lf 125355869642884) (lf 125355869642884)) (node (lf 69823216705591) (lf 130853024677926) (lf 69823216705591) (lf 69823216705591)) (lf 1843297) (lf 3473689))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124898341) (lf 950356287525617672) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614661) (lf 6494019616045590200356) (lf 114912455614661) (lf 114912455614661)) (lf 7449976939)) (node (node (lf 44533509398543) (lf 123154966773776) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686381) (lf 103363220307976) (lf 16174686381) (lf 16174686381)) (node (lf 7584096337) (lf 8560118009296671146032) (lf 7584096337) (lf 7584096337)) (lf 141303419347177)) (node (node (lf 828746454143238280) (lf 131951999451166) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 6789140487533087719438) (lf 101717107875993) (lf 101717107875993)) (node (lf 729161) (lf 1153052362329145452) (lf 729161) (lf 729161)) (lf 141304358985919)) (node (node (lf 1384489) (lf 139650191573046) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 101166881374256) (lf 12819325087) (lf 12819325087)) (lf 942183) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3195197) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 116562057658446) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197744825) (lf 114361557975096) (lf 141300197744825) (lf 141300197744825)) (lf 6778560549)) (node (node (lf 7379454313395251101828) (lf 3441009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488486564) (lf 14966980688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 8560145024297365651492) (lf 1663051) (lf 1663051)) (lf 1080994218402152620)) (node (node (lf 12013707411) (lf 131951059927056) (lf 12013707411) (lf 12013707411)) (node (lf 133602945163411) (lf 6789149491433807593480) (lf 133602945163411) (lf 133602945163411)) (node (lf 696403) (lf 1153049059767681072) (lf 696403) (lf 696403)) (lf 16577880243)) (node (node (lf 1548437) (lf 131951999451166) (lf 1548437) (lf 1548437)) (node (lf 138001394393267) (lf 129752305074196) (lf 138001394393267) (lf 138001394393267)) (lf 1810643) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222793) (lf 9371810780636921724982) (lf 101716705222793) (lf 101716705222793)) (node (lf 117111478853765) (lf 17181425726) (lf 117111478853765) (lf 117111478853765)) (lf 7449927719)) (node (node (lf 1417355) (lf 3416479) (lf 1417355) (lf 1417355)) (node (lf 16040419471) (lf 950373882396278832) (lf 16040419471) (lf 16040419471)) (node (lf 44535523106831) (lf 8560118003799113007142) (lf 44535523106831) (lf 44535523106831)) (lf 16040943823)) (node (node (lf 954846693886673028) (lf 113259898847256) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957911) (lf 8560117987306438590472) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 8707800052675719594040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783987)) (node (node (lf 1351717) (lf 9371783751342576058408) (lf 1351717) (lf 1351717)) (node (lf 12953559227) (lf 134151425392676) (lf 12953559227) (lf 12953559227)) (lf 761941) (lf 3326223))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 12550774955) (lf 8855446071655795523656) (lf 12550774955) (lf 12550774955)) (node (lf 1035941177416278150) (lf 134156257230956) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7047028777)) (node (node (lf 13892722831) (lf 7822176171160722800656) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446957) (lf 140751447777360) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465225) (lf 8707691958588081111082) (lf 5436465225) (lf 5436465225)) (lf 13577312605488510992464)) (node (node (lf 1253401) (lf 6862945487022662680606) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 96766553096206) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826967) (lf 1153035866970128452) (lf 1826967) (lf 1826967)) (lf 17114816747)) (node (node (lf 1324114368224616454) (lf 100067101294636) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 12953575611) (lf 97867943788586) (lf 12953575611) (lf 12953575611)) (lf 1585320401457348688) (lf 3408159))) (node (node (node (lf 84122371432583) (lf 3514795) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416805) (lf 14966489108) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 8560054952304818077732) (lf 114912455614601) (lf 114912455614601)) (lf 16846266603)) (node (node (lf 1225023082331250702) (lf 100065222246416) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 12953460881) (lf 127552476479496) (lf 12953460881) (lf 12953460881)) (node (lf 53331750363153) (lf 8560136023695180660784) (lf 53331750363153) (lf 53331750363153)) (lf 141303419347121)) (node (node (lf 972878684850651272) (lf 7084369466302363254814) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105565532897432) (lf 1153014972625010702) (lf 105565532897432) (lf 105565532897432)) (lf 14564368585) (lf 140204578889919)) (node (node (lf 57727112241189) (lf 116560715481146) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325175) (lf 114361021104176) (lf 17114325175) (lf 17114325175)) (lf 1925349) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 101716705222823) (lf 123159530176596) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197728433) (lf 17181376568) (lf 141300197728433) (lf 141300197728433)) (lf 15638241445)) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 16040468651) (lf 15839518828) (lf 16040468651) (lf 16040468651)) (node (lf 7181262859) (lf 8560172045895129923620) (lf 7181262859) (lf 7181262859)) (lf 131957302001836)) (node (node (lf 46730922074131) (lf 6862900447727854010392) (lf 46730922074131) (lf 46730922074131)) (node (lf 133053122240658) (lf 8707610875103090622472) (lf 133053122240658) (lf 133053122240658)) (node (lf 1744981) (lf 7010591508201761865778) (lf 1744981) (lf 1744981)) (lf 7852679253)) (node (node (lf 1302559) (lf 102265856147496) (lf 1302559) (lf 1302559)) (node (lf 138001260109995) (lf 91270471270436) (lf 138001260109995) (lf 138001260109995)) (lf 1827019) (lf 3318163))) (node (node (node (lf 1613957) (lf 3408201) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 139650191573046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125357748953220) (lf 134153572876356) (lf 125357748953220) (lf 125357748953220)) (lf 15638257831)) (node (node (lf 1417349) (lf 3441023) (lf 1417349) (lf 1417349)) (node (lf 16040583311) (lf 855785089840693304) (lf 16040583311) (lf 16040583311)) (node (lf 100948774286038799349235726) (lf 1153025969352065062) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9372026984762366017742)) (node (node (lf 2080563219) (lf 100065759117336) (lf 2080563219) (lf 2080563219)) (node (lf 101717107859607) (lf 1153025967338799112) (lf 101717107859607) (lf 101717107859607)) (node (lf 679959) (lf 1153035866433257532) (lf 679959) (lf 679959)) (lf 16577781943)) (node (node (lf 1315106069458231300) (lf 105564391079976) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1564735) (lf 97867675353126) (lf 1564735) (lf 1564735)) (lf 794719) (lf 3457297))) (node (node (node (lf 13355835527) (lf 3473751) (lf 13355835527) (lf 13355835527)) (node (lf 129205167038635) (lf 8855446074954330406990) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 6272640672762163413028) (lf 57729796874309) (lf 57729796874309)) (lf 132506789388457)) (node (node (lf 10671480967) (lf 94567664025616) (lf 10671480967) (lf 10671480967)) (node (lf 62125695639569) (lf 78074452492296) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412361) (lf 8707718980185845383210) (lf 53331750412361) (lf 53331750412361)) (lf 132507192107241)) (node (node (lf 84628054252196339615170568) (lf 8855193846986918133790) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825655849) (lf 104463134605326) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002143725928598) (lf 8707908152260916215888) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1144052310303654074)) (node (node (lf 11342766215) (lf 116559775957036) (lf 11342766215) (lf 11342766215)) (node (lf 106115691372703) (lf 107763548586026) (lf 106115691372703) (lf 106115691372703)) (lf 1013431976714764496) (lf 3522847))) (node (node (node (lf 110511187370119) (lf 3309923) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460059301) (lf 14966636582) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455598217) (lf 6936768495413189017636) (lf 114912455598217) (lf 114912455598217)) (lf 16040943819)) (node (node (lf 11879456911) (lf 105562780467216) (lf 11879456911) (lf 11879456911)) (node (lf 106114751766673) (lf 17180983304) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178595529) (lf 8560145030894435418160) (lf 132505178595529) (lf 132505178595529)) (lf 132506789224625)) (node (node (lf 3959676955) (lf 102265185058846) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 8707908115977032499214) (lf 1531963) (lf 1531963)) (lf 14564270233) (lf 9445881518900173848766)) (node (node (lf 31338833174537) (lf 139650460008506) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 134152230699056) (lf 1581121) (lf 1581121)) (lf 1990891) (lf 3178801)))) (node (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 1835104) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151792) (lf 127555966140476) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443547845)) (node (node (lf 1400971) (lf 3375481) (lf 1400971) (lf 1400971)) (node (lf 12819243151) (lf 2097375) (lf 12819243151) (lf 12819243151)) (node (lf 7315480645) (lf 8781695104366632828964) (lf 7315480645) (lf 7315480645)) (lf 13503584177088541573222)) (node (node (lf 1243039678052057092) (lf 7084306412609045069848) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638441930803) (lf 6789194527430081380360) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311307415701) (lf 7010609525898806263864) (lf 119311307415701) (lf 119311307415701)) (lf 16443654372)) (node (node (lf 10551960982613777367054) (lf 116559507521576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150619963546) (lf 101166076067876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2056403) (lf 3547567))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (node (lf 5302198343) (lf 130855843250256) (lf 5302198343) (lf 5302198343)) (lf 15503777959)) (node (node (lf 17043571204103) (lf 83572547584016) (lf 17043571204103) (lf 17043571204103)) (node (lf 1071961176731369614) (lf 1062965523153518652) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967695) (lf 8781695105466144456742) (lf 131405666967695) (lf 131405666967695)) (lf 62129856946225)) (node (node (lf 10268893319) (lf 109961363914776) (lf 10268893319) (lf 10268893319)) (node (lf 100617327796375) (lf 8781695088973470040072) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038938879508502) (lf 8707908142365311565886) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1693418338862825528)) (node (node (lf 94569275629700) (lf 113260972589096) (lf 94569275629700) (lf 94569275629700)) (node (lf 35738356211743) (lf 107763280150566) (lf 35738356211743) (lf 35738356211743)) (lf 1843423) (lf 3293461))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 7010510435711887654948) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8855486620552901755048)) (node (node (lf 7600770206283894702214) (lf 102264245534736) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11216124835161333661712) (lf 93467615510536) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62127843434513) (lf 8781695107665167712298) (lf 62127843434513) (lf 62127843434513)) (lf 132507192074417)) (node (node (lf 101715094462601) (lf 102265185058846) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543129) (lf 129751902421006) (lf 4362543129) (lf 4362543129)) (node (lf 729173) (lf 1153051260938453072) (lf 729173) (lf 729173)) (lf 14093884494345342271550)) (node (node (lf 12282290311) (lf 116560447045686) (lf 12282290311) (lf 12282290311)) (node (lf 140200686117023) (lf 130853293113386) (lf 140200686117023) (lf 140200686117023)) (lf 843877) (lf 3260709))) (node (node (node (lf 92919001325701) (lf 3342697) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915728511141) (lf 14966718512) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013001) (lf 1153018272636338212) (lf 119311039013001) (lf 119311039013001)) (lf 1941613)) (node (node (lf 11879456905) (lf 8855337954478412857360) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 6789140484234552836104) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353737) (lf 7674728336952530599984) (lf 132506252353737) (lf 132506252353737)) (lf 8892402629997261095088)) (node (node (lf 1532059) (lf 9371810767442782191646) (lf 1532059) (lf 1532059)) (node (lf 33539064487963) (lf 91269397528596) (lf 33539064487963) (lf 33539064487963)) (lf 761883) (lf 141304358772929)) (node (node (lf 26940786647049) (lf 1572928) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738222010417) (lf 104465550524466) (lf 35738222010417) (lf 35738222010417)) (lf 7852597349) (lf 3227955))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 90119) (lf 90119)) (node (lf 31339370061833) (lf 131954818023496) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691421881) (lf 103366441533496) (lf 106115691421881) (lf 106115691421881)) (lf 7315693605)) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906250925) (lf 14161510460) (lf 15906250925) (lf 15906250925)) (node (lf 8560262138234951729288) (lf 8560136017098110894116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057873069)) (node (node (lf 1204243) (lf 116557896908816) (lf 1204243) (lf 1204243)) (node (lf 1378164162030886930) (lf 8781388844198808289288) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1080978823360086160) (lf 1153035865627951152) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16577896691)) (node (node (lf 12550627467) (lf 113260301500446) (lf 12550627467) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 107762072190996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 614427) (lf 1157564758318907584))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 7822257256844736544822) (lf 101716168319113) (lf 101716168319113)) (node (lf 5704818693) (lf 114361960628286) (lf 5704818693) (lf 5704818693)) (lf 7449944167)) (node (node (lf 13624500363) (lf 3506553) (lf 13624500363) (lf 13624500363)) (node (lf 16040419495) (lf 1062965521677123622) (lf 16040419495) (lf 16040419495)) (node (lf 1495254455284219972) (lf 6789194543922755797030) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 17114734831)) (node (node (lf 14295441557) (lf 102264782405656) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407757334) (lf 8560090965708674318344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 8707718987882426777656) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1040503)) (node (node (lf 999903581552459918) (lf 7084369471799921393704) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 173726931304492) (lf 127554355527716) (lf 173726931304492) (lf 173726931304492)) (lf 9224371956932425629850) (lf 3326217))) (node (node (node (lf 4764852231) (lf 3457359) (lf 4764852231) (lf 4764852231)) (node (lf 1342130966025822218) (lf 113263120072776) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 13490512007) (lf 134155988795496) (lf 13490512007) (lf 13490512007)) (lf 7584161865)) (node (node (lf 87420906365063) (lf 8264852992934283558928) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055115281) (lf 140750642372676) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092566125265038) (lf 1153018273038991402) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129722695729)) (node (node (lf 12282224791) (lf 131951596797976) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 90169483231246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 1153051259730493502) (lf 1777815) (lf 1777815)) (lf 8523833459)) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 134151559610406) (lf 69823216705567) (lf 69823216705567)) (lf 12986944728738600517712) (lf 3490073))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964965) (lf 1004399483054063624) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 6789167521225479897124) (lf 128106595147973) (lf 128106595147973)) (lf 7315742763)) (node (node (lf 44533509398537) (lf 131951059927056) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953460905) (lf 104462731952136) (lf 12953460905) (lf 12953460905)) (node (lf 6510223377) (lf 8707691961886615994416) (lf 6510223377) (lf 6510223377)) (lf 132507057856721)) (node (node (lf 972861642219094152) (lf 1294366) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288604825) (lf 8560027918612425900046) (lf 106115288604825) (lf 106115288604825)) (lf 5973286937) (lf 141304358953199)) (node (node (lf 26940786663461) (lf 105565599039546) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325179) (lf 103365904662576) (lf 17114325179) (lf 17114325179)) (lf 942187) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3244349) (lf 1138821) (lf 1138821)) (node (lf 97318121824421) (lf 123159127523406) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 127555697705016) (lf 141300197744817) (lf 141300197744817)) (lf 15906709733)) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879669927) (lf 15570985064) (lf 11879669927) (lf 11879669927)) (node (lf 647243) (lf 8707718976887310499876) (lf 647243) (lf 647243)) (lf 1080994218402152620)) (node (node (lf 12013723795) (lf 139647641436176) (lf 12013723795) (lf 12013723795)) (node (lf 133603213598867) (lf 6936723444023752441864) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745107) (lf 8781713125362212110384) (lf 1745107) (lf 1745107)) (lf 16846315699)) (node (node (lf 1810581) (lf 139648580960286) (lf 1810581) (lf 1810581)) (node (lf 103916399583387) (lf 130851816718356) (lf 103916399583387) (lf 103916399583387)) (lf 1810635) (lf 3227907))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 128105521225897) (lf 109963377180726) (lf 128105521225897) (lf 128105521225897)) (node (lf 125907571875973) (lf 114362363281476) (lf 125907571875973) (lf 125907571875973)) (lf 16040927463)) (node (node (lf 1187973) (lf 3359103) (lf 1187973) (lf 1187973)) (node (lf 12819161231) (lf 1044951123838697520) (lf 12819161231) (lf 12819161231)) (node (lf 61028331806735) (lf 8707691956389057855526) (lf 61028331806735) (lf 61028331806735)) (lf 17114718439)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 8707691939896383438856) (lf 135802102669491) (lf 135802102669491)) (node (lf 729159) (lf 8707908139066776682552) (lf 729159) (lf 729159)) (lf 16577880247)) (node (node (lf 1315075283132653572) (lf 7600923341861002149928) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12685107373) (lf 17181212708) (lf 12685107373) (lf 12685107373)) (lf 15101305045) (lf 3375377))) (node (node (node (lf 13355786375) (lf 3473749) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 131954818023496) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 17181802604) (lf 1646665) (lf 1646665)) (lf 108807456308923179341512744)) (node (node (lf 10671480971) (lf 8264898028930557345808) (lf 10671480971) (lf 10671480971)) (node (lf 62125695672337) (lf 1062977069569114216) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510223439) (lf 8560136020396645777450) (lf 6510223439) (lf 6510223439)) (lf 13577312605488510795824)) (node (node (lf 31337759285257) (lf 7084306415907579953182) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 97866064740366) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023623) (lf 8707908145663846449220) (lf 2023623) (lf 2023623)) (lf 17114816699)) (node (node (lf 10847144912192706764806) (lf 102266124582956) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115691405471) (lf 101166478721066) (lf 106115691405471) (lf 106115691405471)) (lf 1585320401457315920) (lf 3440927))) (node (node (node (lf 92918464454791) (lf 3539297) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477755949) (lf 14161313828) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147913) (lf 8707628904894762926116) (lf 128106595147913) (lf 128106595147913)) (lf 15906726091)) (node (node (lf 10035389090457605750792) (lf 102264245534736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16174817457) (lf 129751499767816) (lf 16174817457) (lf 16174817457)) (node (lf 62127843385361) (lf 8707709976285125509168) (lf 62127843385361) (lf 62127843385361)) (lf 132507057660081)) (node (node (lf 1269787) (lf 9371765731446508404766) (lf 1269787) (lf 1269787)) (node (lf 101717040758936) (lf 1153025967741452302) (lf 101717040758936) (lf 101717040758936)) (lf 14564368537) (lf 9445881521099734106334)) (node (node (lf 31339370061863) (lf 123157785346106) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200551833759) (lf 127555160834096) (lf 140200551833759) (lf 140200551833759)) (lf 1990885) (lf 3244331)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 97318121824393) (lf 131955623329876) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695665) (lf 104466221613116) (lf 141300197695665) (lf 141300197695665)) (lf 16443613413)) (node (node (lf 2885804043) (lf 3309941) (lf 2885804043) (lf 2885804043)) (node (lf 12819243175) (lf 16376291444) (lf 12819243175) (lf 12819243175)) (node (lf 15772278987) (lf 8560226089090658467876) (lf 15772278987) (lf 15772278987)) (lf 1957999)) (node (node (lf 46730922074117) (lf 7379409281792660979736) (lf 46730922074117) (lf 46730922074117)) (node (lf 133053390676114) (lf 8781397851398063046664) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327135043605) (lf 1153025970157371442) (lf 64327135043605) (lf 64327135043605)) (lf 7852564565)) (node (node (lf 10551960965571011592206) (lf 105564391079976) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7010609527555859234970) (lf 93469494558756) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2056415) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 9371810782835944980538) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026937276696404100) (lf 17181474884) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16577847527)) (node (node (lf 94567664795780) (lf 3473791) (lf 94567664795780) (lf 94567664795780)) (node (lf 855780697633505422) (lf 1044951124375568440) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465358) (lf 8560226090190170095654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1974385)) (node (node (lf 3691241495) (lf 102264782405656) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 8560226073697495678984) (lf 135802102669479) (lf 135802102669479)) (node (lf 974919) (lf 1153049060572987452) (lf 974919) (lf 974919)) (lf 1144050111280365750)) (node (node (lf 1315106069726666756) (lf 9371810772940340330536) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 35738356244535) (lf 101166210285606) (lf 35738356244535) (lf 35738356244535)) (lf 778319) (lf 3522833))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 12550758539) (lf 123159127523406) (lf 12550758539) (lf 12550758539)) (node (lf 44535120437257) (lf 6494001601647080685604) (lf 44535120437257) (lf 44535120437257)) (lf 132506789159081)) (node (node (lf 113810124955783) (lf 7379472327789397770256) (lf 113810124955783) (lf 113810124955783)) (node (lf 62126769446929) (lf 81372987424776) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523123217) (lf 1153025969620500522) (lf 44535523123217) (lf 44535523123217)) (lf 141303419363565)) (node (node (lf 10330573028832560988168) (lf 92369580261406) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655833) (lf 107761669537806) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 8781695128555888640080) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 15503532199) (lf 139649520484396) (lf 15503532199) (lf 15503532199)) (node (lf 140200686117047) (lf 114360618450986) (lf 140200686117047) (lf 140200686117047)) (lf 1153045214564942040) (lf 3178789))) (node (node (node (lf 110512261111943) (lf 3178857) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234469) (lf 14161362986) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906181) (lf 7010555471708161441828) (lf 128107668906181) (lf 128107668906181)) (lf 16040943787)) (node (node (lf 14026940559) (lf 7600959357463881646096) (lf 14026940559) (lf 14026940559)) (node (lf 132504104607917) (lf 6125057697579801018376) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858284177) (lf 8707718983484380266544) (lf 114912858284177) (lf 114912858284177)) (lf 141303419117745)) (node (node (lf 1302683) (lf 9371783745845017919518) (lf 1302683) (lf 1302683)) (node (lf 34638710399027) (lf 1153049057485979662) (lf 34638710399027) (lf 34638710399027)) (lf 761939) (lf 9408965512754617893054)) (node (node (lf 57728185999399) (lf 109964048269376) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356260921) (lf 17181311024) (lf 35738356260921) (lf 35738356260921)) (lf 133056612319460) (lf 3211569)))) (node (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 139653010145376) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231119024) (lf 129754989428796) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16443547813)) (node (node (lf 1663115) (lf 3408249) (lf 1663115) (lf 1663115)) (node (lf 16040583345) (lf 950356289404665892) (lf 16040583345) (lf 16040583345)) (node (lf 7315529797) (lf 1153049058962374692) (lf 7315529797) (lf 7315529797)) (lf 13503521126143666995278)) (node (node (lf 1243039678253408260) (lf 7822176175558769311768) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 31339772796967) (lf 7231916385199915925512) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771093) (lf 8560136028093227171896) (lf 134704738771093) (lf 134704738771093)) (lf 16443654356)) (node (node (lf 86441664369572064459407374) (lf 123156577386536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224218816401005428890) (lf 103365099356196) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1728667) (lf 3178761))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1006706695) (lf 1006706695)) (node (lf 32438613270539) (lf 131953878499386) (lf 32438613270539) (lf 32438613270539)) (node (lf 6912860231) (lf 134154378182736) (lf 6912860231) (lf 6912860231)) (lf 9076870068535266164902)) (node (node (lf 43432789811215) (lf 7600743184681767469072) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731336846) (lf 950373883335802942) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405532717199) (lf 6936768498711723900970) (lf 131405532717199) (lf 131405532717199)) (lf 62129856913489)) (node (node (lf 12282175639) (lf 113259898847256) (lf 12282175639) (lf 12282175639)) (node (lf 135801968418983) (lf 1153049057083326472) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777875) (lf 8781695118660283990078) (lf 1777875) (lf 1777875)) (lf 1693418338862694456)) (node (node (lf 125355869667493) (lf 8265096200508301541416) (lf 125355869667493) (lf 125355869667493)) (node (lf 69823350956087) (lf 114360350015526) (lf 69823350956087) (lf 69823350956087)) (lf 1827023) (lf 3326229))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131685) (lf 139652204838996) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 7674593222366639472676) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1049465172316979368)) (node (node (lf 1187857) (lf 109960827043856) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 96766150443016) (lf 11879686313) (lf 11879686313)) (node (lf 6510223433) (lf 1153049059365027882) (lf 6510223433) (lf 6510223433)) (lf 141303419363537)) (node (node (lf 101715094446217) (lf 105563719991326) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 130851414065166) (lf 3825541145) (lf 3825541145)) (node (lf 6510288969) (lf 8781713156148537688168) (lf 6510288969) (lf 6510288969)) (lf 115457101795695841518534718)) (node (node (lf 15503646887) (lf 123157516910646) (lf 15503646887) (lf 15503646887)) (node (lf 12819325111) (lf 134151828045866) (lf 12819325111) (lf 12819325111)) (lf 876645) (lf 3309861))) (node (node (node (lf 110511187370117) (lf 3178861) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686309) (lf 14161428530) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035209) (lf 6936804524210208047140) (lf 128107132035209) (lf 128107132035209)) (lf 7584194661)) (node (node (lf 14026940553) (lf 109960827043856) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827363070096) (lf 6936714436824497684488) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709085524113) (lf 8560172052492199690288) (lf 123709085524113) (lf 123709085524113)) (lf 9445818464106941382832)) (node (node (lf 10671579283) (lf 7600959365160463040542) (lf 10671579283) (lf 10671579283)) (node (lf 67624059232307) (lf 93468420816916) (lf 67624059232307) (lf 67624059232307)) (lf 680011) (lf 141303419248833)) (node (node (lf 57727649128485) (lf 139650862661696) (lf 57727649128485) (lf 57727649128485)) (node (lf 1441187619047702584) (lf 114361155321906) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258181) (lf 3309875))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 57728186064937) (lf 1638472) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197744829) (lf 104465953177656) (lf 141300197744829) (lf 141300197744829)) (lf 7852564549)) (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684992677) (lf 14161576004) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769480) (lf 8707709969688055742500) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057823917)) (node (node (lf 3422724115) (lf 8855446040869469945872) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 6272640657369000624136) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080987069898670224) (lf 8707908134668730171440) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16846332147)) (node (node (lf 1269909) (lf 116558836432926) (lf 1269909) (lf 1269909)) (node (lf 105016045559987) (lf 114359142055956) (lf 105016045559987) (lf 105016045559987)) (lf 1007643) (lf 141303352131776))) (node (node (node (lf 1122437) (lf 3260741) (lf 1122437) (lf 1122437)) (node (lf 128105521160357) (lf 102266795671606) (lf 128105521160357) (lf 128105521160357)) (node (lf 11953940565910847266820) (lf 127556100358206) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7047274567)) (node (node (lf 1187979) (lf 3187075) (lf 1187979) (lf 1187979)) (node (lf 12819193999) (lf 1062965521945559082) (lf 12819193999) (lf 12819193999)) (node (lf 1495254456089575498) (lf 8560081975002093977638) (lf 1495254456089575498) (lf 1495254456089575498)) (lf 16175194319)) (node (node (lf 117108257235077) (lf 105563317338136) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091763) (lf 6936804508817045258248) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406036) (lf 8560172056890246201400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 974903)) (node (node (lf 999903581552427150) (lf 7084387486198430908456) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 173727132655660) (lf 129753378816036) (lf 173727132655660) (lf 173727132655660)) (lf 6510321749) (lf 3211535))) (node (node (node (lf 9597689991) (lf 3490127) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380184383498) (lf 9371873840927309676616) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 13893165191) (lf 17181769832) (lf 13893165191) (lf 13893165191)) (lf 7584161833)) (node (node (lf 9731956871) (lf 86871082516496) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672361) (lf 1062965524495695952) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092016033906830) (lf 1153019372550635562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722499121)) (node (node (lf 12282159239) (lf 139648178307096) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 91268994875406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 1153052359242137662) (lf 1728711) (lf 1728711)) (lf 8523833403)) (node (node (lf 1324087979945549830) (lf 105564659515436) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 69823216672799) (lf 17181229094) (lf 69823216672799) (lf 69823216672799)) (lf 12986944728738600517712) (lf 3522841))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723179) (lf 1062965520066510862) (lf 59927477723179) (lf 59927477723179)) (node (lf 110514274869385) (lf 6936741473815424745508) (lf 110514274869385) (lf 110514274869385)) (lf 7449960491)) (node (node (lf 1225023080250851336) (lf 1179664) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11879653521) (lf 107761266884616) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 1153022671488221232) (lf 7583965201) (lf 7583965201)) (lf 132507057856689)) (node (node (lf 972878684850667668) (lf 139648580960286) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495894168) (lf 8560036925811680657422) (lf 864792845495894168) (lf 864792845495894168)) (lf 729113) (lf 141304358887615)) (node (node (lf 31338833174565) (lf 109963645616186) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200551866527) (lf 104465416306736) (lf 140200551866527) (lf 140200551866527)) (lf 1594336947366314084) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 1687630) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115557171377) (lf 129754720993336) (lf 106115557171377) (lf 106115557171377)) (lf 16443580645)) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819243179) (lf 15571083368) (lf 12819243179) (lf 12819243179)) (node (lf 876619) (lf 1153025969217847332) (lf 876619) (lf 876619)) (lf 131957302050988)) (node (node (lf 7748434236364146507923) (lf 6198817661073102192664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102266796662930) (lf 7010510420318724866056) (lf 102266796662930) (lf 102266796662930)) (node (lf 1990867) (lf 1153051258790969392) (lf 1990867) (lf 1990867)) (lf 9224480056519836713138)) (node (node (lf 1810621) (lf 94569274638376) (lf 1810621) (lf 1810621)) (node (lf 105015911211163) (lf 17181081620) (lf 105015911211163) (lf 105015911211163)) (lf 2056413) (lf 3252619))) (node (node (node (lf 1220741) (lf 3293511) (lf 1220741) (lf 1220741)) (node (lf 128104984289417) (lf 116560447045686) (lf 128104984289417) (lf 128104984289417)) (node (lf 125358554284229) (lf 127556503011396) (lf 125358554284229) (lf 125358554284229)) (lf 16577798375)) (node (node (lf 11611021445) (lf 3383707) (lf 11611021445) (lf 11611021445)) (node (lf 16040583335) (lf 1062965522348212272) (lf 16040583335) (lf 16040583335)) (node (lf 61028197556239) (lf 8560136018197622521894) (lf 61028197556239) (lf 61028197556239)) (lf 16040911055)) (node (node (lf 2080579607) (lf 1245208) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091751) (lf 8560136001704948105224) (lf 105015777091751) (lf 105015777091751)) (node (lf 974937) (lf 1153025970828460092) (lf 974937) (lf 974937)) (lf 17114783975)) (node (node (lf 1315106069726691365) (lf 7822284270745919422504) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 12953559213) (lf 93469628776486) (lf 12953559213) (lf 12953559213)) (lf 1843421) (lf 3408145))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 139651399532616) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 17181818990) (lf 57729796874311) (lf 57729796874311)) (lf 132506789404841)) (node (node (lf 113810124955787) (lf 8855193839290336739344) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416572945) (lf 1071984268823871592) (lf 35737416572945) (lf 35737416572945)) (node (lf 7583965263) (lf 8707709972986590625834) (lf 7583965263) (lf 7583965263)) (lf 13577312605488242360368)) (node (node (lf 10330428896601853558792) (lf 7379454321087469649950) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543159) (lf 101164599672846) (lf 4362543159) (lf 4362543159)) (node (lf 1630359) (lf 1153049061109858372) (lf 1630359) (lf 1630359)) (lf 16846315707)) (node (node (lf 1324114369164140550) (lf 109962706092076) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 140200686117051) (lf 103365502009386) (lf 140200686117051) (lf 140200686117051)) (lf 141302345474257) (lf 3473695))) (node (node (node (lf 110510650499207) (lf 3162467) (lf 110510650499207) (lf 110510650499207)) (node (lf 59927477723173) (lf 14966620196) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013061) (lf 1153014974101405732) (lf 119311039013061) (lf 119311039013061)) (lf 15906726059)) (node (node (lf 1225023082331250696) (lf 7379562399781945344016) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 16174686353) (lf 130851011411976) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192721) (lf 8781496952580097933360) (lf 62128917192721) (lf 62128917192721)) (lf 141303419314385)) (node (node (lf 2080595987) (lf 7084387480700872769566) (lf 2080595987) (lf 2080595987)) (node (lf 864792845495894168) (lf 7674728318260832927758) (lf 864792845495894168) (lf 864792845495894168)) (lf 15101272265) (lf 9445881521099733975230)) (node (node (lf 26940786663433) (lf 131953878499386) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114325151) (lf 129754184122416) (lf 17114325151) (lf 17114325151)) (lf 1925351) (lf 3309867)))) (node (node (node (node (lf 80273610948740) (lf 3440961) (lf 80273610948740) (lf 80273610948740)) (node (lf 128104984289447) (lf 1736788) (lf 128104984289447) (lf 128104984289447)) (node (lf 869299194305118384) (lf 107764756545596) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906676933)) (node (node (lf 1171595) (lf 3342709) (lf 1171595) (lf 1171595)) (node (lf 11879637135) (lf 16376389748) (lf 11879637135) (lf 11879637135)) (node (lf 13893197963) (lf 1153035864822644772) (lf 13893197963) (lf 13893197963)) (lf 69826572574799)) (node (node (lf 1243006692703223812) (lf 86871619387416) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1089973376620322962) (lf 8560054936911655288840) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 102762089264516544363790356) (lf 1153035865762168882) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1675403390463279188)) (node (node (lf 10551960982613777399830) (lf 109962437656616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150620029098) (lf 96768029491236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1826971) (lf 3482023))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 109963645616186) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125358554259588) (lf 127557308317776) (lf 125358554259588) (lf 125358554259588)) (lf 16040911015)) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 1071961176731369638) (lf 140751649833016) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929432590) (lf 1153035864956862502) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856946281)) (node (node (lf 10268893331) (lf 7600959361861928157208) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 1153035862943596552) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 8707746012778725933118) (lf 581655) (lf 581655)) (lf 7986815033)) (node (node (lf 95119098552453) (lf 7822320299542938452008) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356244511) (lf 103365233573926) (lf 35738356244511) (lf 35738356244511)) (lf 1040479) (lf 3178773))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 15772115115) (lf 131955220676686) (lf 15772115115) (lf 15772115115)) (node (lf 57729259970569) (lf 6789149506826970382372) (lf 57729259970569) (lf 57729259970569)) (lf 1080992019110461640)) (node (node (lf 13892706439) (lf 94567664025616) (lf 13892706439) (lf 13892706439)) (node (lf 11216124835161333661736) (lf 90169080578056) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62128917192783) (lf 8560226092389193351210) (lf 62128917192783) (lf 62128917192783)) (lf 132507192107217)) (node (node (lf 10330573028832560971784) (lf 9371702681051725103134) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 114358739402766) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 1153049061915164752) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902529118)) (node (node (lf 100616656707719) (lf 102266795671606) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575583) (lf 127554758180906) (lf 12953575583) (lf 12953575583)) (lf 1153045214564942032) (lf 3195173))) (node (node (node (lf 84122371432581) (lf 3211625) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 14966669354) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 8560081973902582349860) (lf 128106595131529) (lf 128106595131529)) (lf 16846250155)) (node (node (lf 114908697059465) (lf 7822320286348798918672) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751733905) (lf 6272631650169745866760) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353743) (lf 8781505959779352690736) (lf 132506252353743) (lf 132506252353743)) (lf 9445818464107210014928)) (node (node (lf 1269907) (lf 8855301933377975222302) (lf 1269907) (lf 1269907)) (node (lf 34638710399019) (lf 1153051256509267982) (lf 34638710399019) (lf 34638710399019)) (lf 761931) (lf 141304358904033)) (node (node (lf 57727112241161) (lf 113262583201856) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356260913) (lf 101167015591986) (lf 35738356260913) (lf 35738356260913)) (lf 1876069) (lf 3162419)))) (node (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222821) (lf 1966192) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620096901296) (lf 130854501072956) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15369543845)) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 16040468623) (lf 1044951123033391140) (lf 16040468623) (lf 16040468623)) (node (lf 7315628101) (lf 1153051257985663012) (lf 7315628101) (lf 7315628101)) (lf 16175194347)) (node (node (lf 10268876947) (lf 92369177608216) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930791) (lf 7674638242969750470664) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206549) (lf 8707709980683172020280) (lf 134705007206549) (lf 134705007206549)) (lf 134706416615636)) (node (node (lf 105014031999119) (lf 131952670539816) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 104464611000356) (lf 1548349) (lf 1548349)) (lf 2056395) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3359055) (lf 2617319431) (lf 2617319431)) (node (lf 58827831877675) (lf 139650460008506) (lf 58827831877675) (lf 58827831877675)) (node (lf 12027736546106405347334) (lf 17181573200) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1908841)) (node (node (lf 9961593089371192508422) (lf 7822104113566684741648) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071961176328683662) (lf 1044951124778221630) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297862) (lf 7010555475006696325162) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856913457)) (node (node (lf 10671546515) (lf 8265096191712208519192) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 1153051256106614792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827033) (lf 1153049060707205182) (lf 1827033) (lf 1827033)) (lf 1693418338057388088)) (node (node (lf 1026915284316102788) (lf 116559507521576) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 69823350956063) (lf 127554489745446) (lf 69823350956063) (lf 69823350956063)) (lf 2089183) (lf 3375385))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538393350187) (lf 139654083887216) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877768) (lf 8560036937906308562980) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1080992019110232232)) (node (node (lf 26939175854089) (lf 113259361976336) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460909) (lf 97865662087176) (lf 12953460909) (lf 12953460909)) (node (lf 7583965257) (lf 1153052357899960362) (lf 7583965257) (lf 7583965257)) (lf 141303419363505)) (node (node (lf 119309428007061) (lf 109961766567966) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719529) (lf 134149948997646) (lf 106115288719529) (lf 106115288719529)) (node (lf 794713) (lf 1153051262549065832) (lf 794713) (lf 794713)) (lf 141304358985975)) (node (node (lf 15503515783) (lf 131953610063926) (lf 15503515783) (lf 15503515783)) (node (lf 105015911309471) (lf 17181261866) (lf 105015911309471) (lf 105015911309471)) (lf 942181) (lf 3326245))) (node (node (node (lf 92919001391241) (lf 3260781) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304007577765) (lf 14966734898) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906121) (lf 7674674287159932289060) (lf 128107668906121) (lf 128107668906121)) (lf 7584194605)) (node (node (lf 14027202705) (lf 8265069165716397735952) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 7010501413119470108680) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 8560226095687728234544) (lf 132505178546321) (lf 132505178546321)) (lf 9445818463007429755056)) (node (node (lf 10671579275) (lf 8265042151815214858270) (lf 10671579275) (lf 10671579275)) (node (lf 33539064422427) (lf 96766955749396) (lf 33539064422427) (lf 33539064422427)) (lf 1007699) (lf 141304291786976)) (node (node (lf 31338833158153) (lf 113263120072776) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047702576) (lf 127555295051826) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7047258149) (lf 3326259))))))
set_option maxRecDepth 524288 in
private def p24417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b5601380b4900322bc4004e898b5e05d42e081390ae235d46d585d5080e102c74481909ce316c47384ed38d523b42427c8af109e14ea768c72b0e5e17d2767c80907493b3673e84009bab14346ea4ecb8b0e39ba764c5bb09f615bc2e84ec7876a0fbc603481d903e2072739c8130f7e0ff40a8839f1ce53b1645a8845911e2112761c05f02a93b062d987270e8e0f0c3ac8e790b913afe28085d69afb17041f38d7c9d7b158c75dc6450e7d3ae62dd8eb09cdb36847364eb787920eac20b43d382ea0f4a75ac50f0b4939b61ee839907360c247364eb389d6017c5744eb1828a0fa46ba4e8b819a005a734c5c1079a35f2434c813103622bc43587c910d23a2c0cb47d39cd204bc4368197103e1f4a401c8a110053abe0a88ead90ca3aae45087c09d5316bc2934ea79026206c457886b0f9221a40cb857b0b9139961de8e651ce9394672888ac9d4b16fc1ed81a30b461dba750c13107823a82751c5bf07b635d2743ce870f913a862b085b302e63a440cb4e9f8e961d242fa4e7b8b6613742e347d18fa239ec1ff4e9d8b7e1d341f387748a4f14342934e9b980e0fec5f34e99828a35d274bc11102a1148e28685229d2b21ac4344e9382160c3a748cd8302a102460978e5e811f023c00580909d1f1d341d84e8d8d2a1b3a745c5310b911ab635486ad0be93a260b48097008e398a72cc5b71cb13a1e457886087a717041e98145034539662e48861115e1f244568e5892a7050c4a94e8582fe03040d04e838b5e0642740cd771cff0ff473ec8691cf721ac40d4e7990c239de45788ac9ceb16dc39483bd0eb139ce08881909ce304940c84e6f8b6e1ca41e387589cdb095c2fa4e6b87be05146be4e698ac21722733c7591ccb22b4457881307f9398e091811f002d398622084869cbf16e41db8173032d3976230884b9096396e45588329cb3065c29c875881db02f40764e5790d61f4272ac86910d62292729c7c91ca322bc4094343827a1cc41a146938b761a4a727c025036139362b585b10a49392e1ad856702a918ee31d86390aa539263a68e478e621dba44bc63b112d391645287c590d61f12721c7f70fa9390630686589c7f183c32c4e3d8c22119432e4e3b8c1a1a3271cc38304ca37d271bc5f10e3538d62f9871a9c370c641b44e0d8cde026c70d47d99c1a1f6270fc70b067a387c0f047eb8dce183431982170cb11f863338e328bb7010c3f081cb0bb617840d78e311c651f863f087e3114e22a43ea87eb035e1774719480f910a203a719c095048938c63f487d49c5f1c241894e2d8e1a0c4a414c85f105138ae6fb87d49c53185438d4e278c5e17d243ec6b710f9389628a84269c47097404a82410fda22643ec81b49c43004c1894e1f80260c5a70ec3b7076a256270dc27904b138662b585529c2f17fc0da489780ae0782290c0370a411e563ca8896830706140c180169c2b184c6ef4e1387f60b5a708c6130385383e3f6878f1b891e263c480088f171e2c0044e0d91322032705c25b1bbd224e44988a910ed1fde45387f68f3705543cd87c69c131c5c08d88958f262252703c7fb11321fb243ec6630c4a1a0c2f3887d114e21ba702c6130381380e30c81c09c03014c2a94dff80ae154a143c031050e06ea6fec61d037937ee01881c09bf3042c6e948818f2a22026fbc8a70fc11f9601c861f03811e3e3c787e49beb19941214df38d1237c6335866d0b4937be3f088a70fe537b6384871a9bd71f8c6f4c8a90fd5379e01881ba9bcb041c1804de38fd220226f0c61d1bbf00c40e147bb8072187c21947938f261eea6eec61303791fa645387e89bb71f8c3fcc8a90ff13766003803b06060c640f04dd78ad637562d88526904b22644124dd38e120c526e8c21f0375373e01c861f037d373644c87d89b97181401081b49b9319e405282588d2716b42b485d28d1f1a3c2f586929b8f0a0c3454dc58086072a6e1c7ad1b8322bc3e44dbf8c5a195a521ca4309c2137c26589009487290c47d84cf11e9290e27384d1148536f60bb817b062936ee26f86451aa536e601f8db78c52072a4c0c0a50b4920de30787188f33227c45088168ddf1bbc4a7864713011e5e45188a50f2e1e6441b87c508be14dc0a94db5911e20da6d9c5bb0ade13f42e94db192be19144b14953818a36aa377c64b0c8a254a330c6ef0cbf19842f4865e9b5f16ec28685690aa536b60f881e5160536ae0ba81a09b5316f46c7446588ea11942a94da79b4e1b243638d2c9b4f338c3618ce49b4b19c43594da3873a36863a8874f0be912260bf8016890712242a084828a43148430d84369b3f187c0e146718ce619c42d24d9d892a169433884c69b3705dc0bc80169b3315cc0b44d979156212a6cac48d0945364e24b84c69b232e8410f8be88ed716fc2a9876b0b49211e3cc88469b1f11042624d8d8e9a1dc26c5c5bf0e621d343ba82ab0735362638683149b0f2c2458d81f5164136160aa8d838f9222bc3df43978eb205ae3e8886b116d058e0b5854502c50e361c680a304b10e561cb85a30729360631286670d3935fe30786569afb06040d14d7b8ace0d5439e4d79877635ca6bbc5b30aae169c2e44d7582ea068a6b9c135032d35c62d484e5094535be2d984ef0ac217326b6c5a90b6613942e2c5610b8935ae04c8d69813a16926b3c5eb006a070a6b2c10b0625) (q (ReplayFast.packedGroup 6 0x4bc05e87c702a1397621185ab1cba145a757ceaf0b8d3dce01984329ee31c346b24f6f907212a27b6c4b11d8a1d5a7b5ceab1141035606a8daa9ed3025c05a4f678aa2068a7a6c4f31e993d9627d8f638b5e15bc2e94f61887602f4450883508bd3d7e0b98f249ebb21143e74f5b8b0a128a7acc4b11eaf160c3ab4f559ad602d2765cdc11cee35ce7658d729c8b3d2c7228efe91431f3442188a09ea7009c05a801101113d463a38f4f8e4a1d62786c7111e1912f633884bd09313bfe1aa8efe9e9b11042604f4b82620d540aa4f49887612ca42bc85710ed3d1e30a868a914f051c4534f458a2e365c43185c6818b16ac21180c50a2d215642a88b69e8712c43658847908e22426bfc60f1c6e35fa7a0c13f002d3cfe2b085cc9e7b20bc459875c8e43186c219471d8e4217b438e4f3b8b5e174a792c74707820e5a790c48d09653c4e2c284b29dfb18442194ec183a20d1272cc64508c136e642f8db91cb21084388852a9c9f05547558e4e9d4f39542e64e598c8a1d02727c8650b99371e6e088610b9936e641a885f0c8a116c29a873e9b5b12342584d9f806e10ca6cec69709611e7e00d811300ce1e2c3cf435186a23c82457c029005a1492455c147115301342a948a78282005a191c351064522862da8f24913f16cc75348698b6621a23cbc5650f2d22662b98f12911f05cc72c48878ab23bf2442c55f1d81220e2de8d9c90f700c46cf48738c16393a438c66b1b8d21be0f78dac90d707dc6dc41998b7206622e6c5b30b9912ce2da84b28a33142c28c45cb8b66172a3acc5b70eb106762dc819c832b16e40ca419b8b72066a3abc5b70ead1d762db875c896f16d425b44b18b6a12c225ac5b5096921564358854905b21ac4164009913200223d0c8990f41215e45488568f1722a43c548239152208a405c8a910151f5e45487d69077223c41d47b3911e1eca417c8a1105d217e450889e90a322ac4284839915620e2429c8af10a5201e457880690232044443485d902221ea415c81110551e3642f878c8f53217c3d447a390be1e8a3dcc8850f71179e45385e6887f229c21f4789914e1e2242dc8a71105179e43785e690b321cc2f3485790e2179a2c4c85b0b11215642e858890a7215c2c4485190b2162229dc8530a7520be428853a905b215429d443f905a10fa3c6c82f087d00263c680089e731c94775c74702e63baa79bc62903993cd6307871a9e6704d40cbc5b9032d171e2d985c69e631c24086832b06253c2e0ba813903451d6e2db875a9af71c9c6bd4d798b7235e2774c5731e15363e2798d8e9c9b14347264e1f8c72387a4a9c5c112a536ae2e08daa9b1b16fc6c64d938b7a364a387c50f0e1d043e288810e8baf16ec2eb45d58b7617522e9c5bb0ba517462dd85d08a57143429545258a1a1492294c50d0a5113062de84c08bb316ec2ec44c38b7a130a25fc5bd097d13162de84c4898f16f426347758b7e1dd23b6c5bf0ed91dc62df8770834f17040d341a18b8206820d1c5c103451dbe2df876e8ee716fc3b943df87be3ba2797c0ad014e3cb600b8e63026e059277ec4e11df93afe2d785bb1d7d3cae0ba8f29828a0fa40d4c5c103513ac62e08eb09aeb17046ba44438886154a793c5c112a6029c0788017027e36aa792c1950b0a12ca791c44109ea121a790c1310b8b15842d981551d5a171278fc5611aee1e6e3cd886c9e3b03240c083e3034b17040d24e998b7e0fb474c4f1b804e021a78cc5f10cb13c5e09883249e2b16c40c881290242029c00b4e858b7a11042a94e5b8b823a1241ec86b1079212e21d8d9508ba396c41c40c59096116a060c0c1018a005a2e4c5b30b913c4e27f808102ca153c2434f1182aa391439f4f0f8b7204bc0cb4e519ca21002786c1110a4d1f2629887c8906b228441a47c18f82228440b83fc906320c422d4f0b827202040b24d8f8d4e363a733c5b70e8e399a784c73f113622b645785b7115a1d623fdc8990ff53c1e72a873e9e0b1d1c2db83c30e521d62781c5110aa539662af8747078a3962780c3531dff1c9c39f4efd8c96018421184609c8f17041f68e46906320fc4184d8f8b8203646c745178a16145a76fc5b91dbd1f262dc84011026205c45788a10f92227c0cb8efb8a721cfa6a7c4231a9d3be63e488af11361cfa776c42308b53b9e1df872506b216e409785671dda3b9a3c8c7fd0012217c3c847d38b721f4a77bc12f02a13bd60f28be29ddf020427f81029dc301740aa4d738b720f1c6b94b158b7e3b82582c1631243059409e8368903f1cfc34b8eef11451ed640f87b491ab053c75587b091732cec58281eb162920fe457883e90930174030892082af235403188b8829f055c298814e8f8f1f1c2da84b5103e2122779ceab102d3bc6436881d08053bbe367888d911e22326c3cca70416361a776c8af1026226c3df84010e7e08240aa432382620c8c0fb81549ca70edc09783fd1ca6397a6c5c3e10302362c7744eeb878a0e5e2db83969dcb159c7724ee98b8205140c081a89c931cc42df83e11c921d343ba86a50f0d3b9e3e488ad032e161c3ac4ee582a20d06722873c867f0cfc2a88340872f0e5c0cb4ee3824a04f42b681669cd717047354ee187c23922733c7250772399a76fc1971dbb394c2004edb8102366276cc5bb0efa3afa76bc07700d6005a6ebc50d1bad) (ReplayFast.packedGroup 6 0xe6c2d2825504ae12627acc7291d7a226c41f8e77141e1a5c21d8f589e1b3c340a8483d891a1a5c253883d0ead3f9e3938fe6a08f0c44386870b0edd3a2e81984931aea05d40d2812902863a2a801c79f1f97092c12a80b49ee31c6c30d85248ee3163c2c8839a8e5f1a943b987710a861cbc2c785250a4e186c74f4d73892e005a49fc66d0931216601780330a49030681980c08a77211429d479f87363dc41ca46419b363c52060c0c1091340cc0d381a502861222063ced10ee5030e06180c7002d124e2d88d75206605d42a28143034a149404b8033002d10fe0189002808324fc0208a1a822b1dbc769877080830d248208a1706be278409887270b4e142c6b985610b66078c7e58d771e3e1c4c38a886110c62194427883910be3aac0208eff1d76054432081150a2a2164033879f0f3a179c21f849309ae128a42cd041142e0d7c4f08fcb02620d242b08d7710ca3aac0a885151ae61c9c42f8ebb1dfe1904430886310723c7c38a87130f1b16cc6b8857d091a123c427885900821e32822c5610b913abe2f683109ae7285c6bb886510be218c41c88611cee370428590410ac216cc1af834913c2287c39381311af63bfc4278eaf208e150c2a2904512ca3e0c6b989f114421d341e787790edd411e21c863f0b4e411c503844f20913abe50f85a70992412c50384ff09e6239c5078eaf0a2a3652825c4c9209311442e24f27820602b47935047890e016c78f50459cd23a8c4f88f051441410e326885d0fbd41061b2892ea07f1d1c7ec503d97c22f941bc8bc8a07706040d24fc99f923cca3d3c8230f4d31a61358c689f973f2c6bd5039899a258281bc5ff036238ac0e54f7d81063df2757c5a70aae3aba81ac13f1cd140ce09f8d74a06305d40c8502f8f4621e2816c4bb0a0d3abe2728eaea0571334814c48d0969409e1258394a04b167c3b85023826204bc4ac4f4182863d026cec4df091a10ec6ce501f819206927f1c3cb08353a963bd8ea49ecf0f5c06481a69d4b3d9c2ea85430a8a3a927d8cfb10e7d3d9e2c8858f07b63d9c1ed876e9e4b217c39f493f927e16bc7f18fe90e4e407c81184110ef606440b68f24a047285c2d78fe51f3616bc7f28a072043108c61a4f2592ca3c94510501f8b5e3a844f8501d82ee12642d24fed82ee06427f1c5af02ea06442088fe29fd30d7c4f04ea182f60eac0c8493f927e0d7c4f08fed1fd204444b283650692286c4f88ea1125d406e1ec841a9d2304d47488f32927f24fc1ec893f0ef60b940c5841a9fdb0d9449f8fed1d453df632a84ff090524fe49f835f1fd20d940888349142e27c480c855b0a1628844f0892f0b6e3c1409888b11166365c42f8eab105e1cfc0a984390c7e016c2288a070ade12142d58f7ca0331c9c3928a32a02f15142ea493f9fd227c41af836502220d2449f8a171436142c2d985a713c21c9c497813114421d1c1e18f051fb222c445984c91b2e217c755882f0a2e1cfc0a98451084218fc02d90158906281a809d01313e60f044b3501387860f1c4ad4ccf84ba09ac1348cce99db098c1328cec829304240a45011806a403e30e81c29e4b04d4792500d801a0054095493f8abe24fa79ec43b1e79402e2bc85c8a0131d6c73c85c6927f156c2b3893ea00f11e423485528c6318c431785528fb3098c1348cc4874f06bc3ec83a6a00b1ca47eccfd90b8d400e30c828903853fa61e58fe89ffb04c40a84fe99ffa0d941d5817b022200bc0958109021639a41cc874306ca0d7c1a4892f13c228844b2856702623fa47375001982a102c6114fff8846145a72ace550b8d3ff61b283ab079e3f6c0858fea9ff7159c42f8eab0e7e14e40a84241812a09027fcc4f70bad3fde2bd8579072d3fd62d785d49fe7092c1cd4ff184960e72129c2530be93fbe20885d49fdb04fc7f5c02f02553fa64598eab02a13f9e0988ee49fcb15bc2ea4fe38baa10142a281a29bd337a43fa4fe1888213cc2434fdf89de172a7eec3bb026a227c1fe4d99810a0d8c09e8d989fb705ec7de4e4d885604a47264fd9915a21827ebc00d01113f563988fce9fa71a943b84ee186ba3b827e8cecb10c13c6e0258f1a9f9f1a943b94fcd8d4a36327e5ce551aed3f267438d769f8f15440d44e4580be19147224fc5878205cc4308dc11e653f0e40288031cae22cc6b94fc18c32377a7dfc6b105793ef63a683989f7701747dd835d114a1f140aa4fbb86ba191c3a04f7f817a3dfc25a4fb98b0a129a7dbc25707353ed605e80e6908702f40ca435180ba0d420bfc82b0fbd033e0bf80cf034115fe32285630e4a16dc246843b0d2e12c4421884508be22d42bf87569f67112c2a94f5f826a3d7a7d3c0bd1e9120f641e88b688bf217c41a882f0e7e117c09683491f4d3ec641688a49f5f22947d6ce950b913eae383871a9f531d343ba4fa780b605a27d2c441097d3e8e038813b02c93e862c184a69f3f02040b14f9d891a214a7cdc033086136b621d8dac9e8b169c2ab84dd08463d127ccc1a91f2f033406980169f2b1ce46074f939b3606427c8c6dd0ee93e3e03f81629d1b02dc06f8e8d098d3e360e182349f17187c21b4f89986e2ef40f58ba29f0f21144334f85827205a27c1c3c102e63cca7c0c13b1e593dfe2c281949efb108428b4f7b8a9a131a7bcc3ed03453dde0198f549eeb211445a875a8f8f))) (q (ReplayFast.packedGroup 6 0x37a6014808a85b737a416d506d807a019a7afc7291ebd41ae35f82d6a0d338ac82f50678b82419c4b4c3bf077a0ee44b450678b7e17048338a29076e25b2833c5bf0b820ed41dd89749fe3165c2ca85bf0b823fc41f8496f878a26d21e1c3c7078625ba82dc03f20b528d61e08a34839b00fc0e6504d8b7a170404b904ca0cb199c122504d81e24132821c5ff0d7e189482181aea0c71afc830c6250c99417e021905a93570efc4d5505d8f1e072a82dc62b0395416604b80da9b6f010c6db50578b9617342bb852d096541560e590538c9a21743f3504d808e036a825ce31048941062b885d4a07307f41018b1a9fcf00740d84fb588e61eea16cc0430c520b646f781ca9efb0f5c80f4dc7817a13646e381989eeb10ec26984b29ecf15c40b34f2385d6105a78ac6690d1135b602481591ad910d623b8611005a10d2786c4d11f693b4e2ae85cc90fb17e443e4e878a5a14dc2e38e87032d049e34b8d9d0e523dd203bc56d00ee049c0b24ebb824a16c42b685250a4e186c05680a7086602047c081649a5700b43088477086533866958ce10d8a34a274bcc4917e21b146214e7b824a1492734ce691902317c0f98b029cd339a40f381ff162139a659581e919553956446886699d70bec20d4ccd889a195a584c99f0c8a265a249c49303fa07c41048af48927124c10181eb1611124e2498af8998333046668c8504ba33aa660ccc104be09a46354cc198ee098c6604db195d62efc0f48ba49adb00a40464d3584c6308a66ac10b062d327669a8cdd04c6327262ac6d31c81258e26c8c3e92c30de466a48d98f6a21b23e2c9910c8e277a1a9c35308a11d5e020836c8e5f01b41b6457d9caa1cfa28dc2651715124e0fb8c5488a3157c3238f070b91101611081ba874718640de419f8b5a15a42ea41498c5e1cd2036c36500da24ba03cc55f0b9101b63ab8a1b0ac20e8c020835f069216c40368959092605d446c84e50b9a21844328e771d56067c096840480db0e8c0a4875714361584036834906be01043e288c30a36219442f8eff0c7e218c41c84210b5201e44af904101063c8c4b090391b2901e63ab8a1b02920e8c2d4856100da04c41a4835f00821f14461851b10ca217c77f863f1d56218c41c88611cee200476984210b66113426e8db100f204440a98451109e15f425140798f760bdc1af83a31da601041a4904b12b63c144b387790e5e0c940e2823500f210cc30b80fd0dfd1cbe1d9872e8a370e8c3ab8a1b0082146c2d48e7b2081146e2d485c709ba138c81c895f1e1a258a202c40502a1124e05689530a3510160888191080a124a28dc0c1080a19020a4c04100da052409885b10eae286c2b083491d762194294414982ea16c42a2851b1aea10140c8406d8eae286c1d1804106be0d2403681490f8b35b44ac4149808216c41a487c502921514562c3d71ae91f1602085b10eae286c036856106be0d2427285cd10c2219473b8eab033e15140968e970a49067e6ba8ea31cd20ecc4f18f5113ad0526292852302221c447f3406d87460104286835f0b622b14292852302520484388806d11b2230c6bd872702ea226c73b819f0286052400b419f9d4639a44748f0511b505262e080971ad606943a183b307b61d64474406d808216c456285230e22149409481110eae286c2b083a306ca0d7c1a482f71e2a067c4ac81491af601b402788a502063a547be419f825a1c442b08f670e7a229474a87c502a6016c060819f02063df626485cc9ecf1c9439389e307b6030278ac35f00820e8c78a85b1158a148c3888757143615846bd88a51d2a3d9c826895f1efa258c828c5a909c6171a562c35f00820e8c2a28f150ad616c43ab8a1b0ac216cc1a49051118623746ba81751d4639a4202840b032223a446d81111e0a2b1445950518a8a0e8c827cf6712c941362d48e7a958b1c9c098885f1d563bfc0a9845708a22b144174f1592b23c5446c50418ad615144af8f159aea05d44a984051e293fde06f8b609adb3fa44af85b11ad93fa62b084eb00be17347568f4a9adb04c42b58ebb10ca35b242bc8570c993b4e39389589d4f00d401c85249b1b16c429145298b5217221d1c34900821d5c50d83a31fd20d944978529143e3f8451081350abe16a42e4886110ca37047558f83209227c408883cf0e5d14a67f08a21026a1c9c2af8ea7140e15ac2d485c910c221946e0885f1d563aec7c18d7b2092163c4f8871102220f3c6c685290ede10a47694fe1826a1c9c2af83c71fee3f467e885c89e1b19540418fe087470d7c4f083a30eae286c2af8041069204d48208f0d0ad616a42e488650b623aea786c7271d4e281a75dc85f1d563c32753c55f09d23a9c75d500197de3f0e33f89c887471d5c50d804106ca0d7c4f0892f143e04d439384110abe0d241f9877914420f1c7e18f5f20020c844f8904b074604444068fe71d221fec381816f0609412e2d88ea08f9f1f3c42287cd0b7202f421d882f0afa12ca824c56702a11d5e02085690b5a17543be8a1f008215a42d685d50ef628841a4835f06ca01042b485ad0baa278420586931fde1d5c27c84f1125e281c4738f598ace39123abc5ad0d2613242dd8f59140e13f43ab4f0d8ace3c346bd47578a1a283c4738e4d0d2e12343ab88b5108a12d405b80bd091225923abc7291e0a1d5c4f8874302f6) (q (ReplayFast.packedGroup 6 0x27c479c8a20939b27544e689cf1eda27428b2c2eb194d054e2b3812f02a5458e2228e18a2c337242d24c9f84d2327a254c3af0d1d129625285770951457e33f8c0e8b0f0d542c34a25878a0f1c512515d8c8e26da8aad1550c2e16943a88688a2831ad48a04efd88e23bf28adc17b0e9a0e6a8accfcb0515455e0c385a4a2ab185c3368688a2a703fc630515181621a3a8a7c5ef0d1145365798ff79fee2fd28a5c2df22013b960978ee4a28b04bc8a251498b5e16ec0c38d6b0b4a02d427c84989c6b17ac71a5147817a12ca714d1231c5145163928ee4a287011c04351418c8e2c2289fd137181d44f63238c40a27732640ff8b38a27334b46418203165944de5c5814d15d944d60fc8d0684ff09fc3475133867e0d140a08314a263076c1a2512f858e341a896c271223d44ae0978842a2531cc43b95127850a1a3a892c6150c2e14aa891c5ed0be61a223cbc64b0f2d448626685cc879f0eac3bc83cf19d5447e04d80b4a23b0bec3bc841c8d3f1a7c15b511b83b60af288cc61d0381445e2d890ed9bae43b238cc6150e3133466688cc504d231ba88aceab1dc1444e22384c6a22316c42d2510f84960ada886c5b11ee33dc46ea510b802e025c15a510981ae005a883ca4900be2412882c4dd09ca2372856c4f32159440e34285f49ea30f147a8510187a2105a7dccfb91e1d3f561ea87791fa9406e3bc901a821305d46ba81a5012e042287fcd99124143f62728c3ca1f7049462f856d1ce200cc86490b31b3543e60138417068a03ec10a804b011543de1ca8329056d43d635887750b3e43ce26184c708821422878c5a50ce243c24c0c5bf0e9a26041cd50f18d621262877c35d133d0c267d5871b06120e627dfc1d105ca3efa876c7bb0a5523ee26e88faa02f15b480b50eb87a23c8a874c4452189439e2b381550e7e016c31f8236a1c33ab48224f6f8b52223a762c34902d2059c50b805b02223b12748c125219222bc0b24a2989be19147b78535018925d6165840092db0eec1db8a2892d325a44b689749cc315bc2788e608f9305cc1db87c921c939be16882cb131d1efe6e08e7721c1161e09881511d221efc2c38e771cdd43960b983b71dbd3e862bc8fa0a1c704840948016915b1c941df84011dbe204c2c388aca1c30efc7a785871e1d437e1dc8e511ef9422e1d089c89b070edc097908b1b06392a86ecdc11cee06642c38f4ea1b7159c1ad873e9e23159c7884f6d891a10ec7b650d98c9e194c74f50d78d4a0fac15e4feb9fd60642661cc7919da330a86ac3e50e9a3fca869c7270e4a28aa868c2dd03a2229c12682b495a32abc56686bf15a13fce0bd83ad1fe5433e12c85eb0385407600a85112039433633f86cca1973904306868ca193317c2b68721202d3e062a28f80a18f04dc087453d8a7a15240b34f9fa0f60782490c573010224847cf496d876e25b2862c4870902184421b50c38b6215b485850c1808e42fe013808aa17b15cc0b28167010a0da268bccd91a2e0de469950bb8ae6317c092847302c923fe27384e3099e23fa423c50b0b56214240fd029108e1b3a3a0c725103d1cee39d852f0e813b1626f86451cb920c639286970eb63b1481444b18ab6283c503848d087619142118831096142e662f901700ee1c8285bc13d00fe0d8c0b44ec187d61cc409e83631d8142d60688d92a16704ec0398164a163317c80b861b10b210ca857c5710b5e03f42e95017824a37522c8c1a5034e164480b50ad8d4e36a27b6c7250e8e1a5c7b650ab8ade13c42e94f6f8b563af42118f6f113942a627c80cb0a82174a065c0cb0d621312853c5ab1ffd04260a18109002d25b61da83b912d9410e0fe904285b307c416c43538e4e0d4a670cda719c13b862b38ee0814316340504e5d8ab23972062c55901890f0e1de83c2a073080481c4ced84ba33b277fc5671dfd3d2e2b38f4a9e37085478d4c558c5a3152202c02b08093de60a28f78a13b16bc6d9501f8ad242727bec74707723d3a7b3c361027a3d9a6b9c4c50986111c6b94e198a1a386276bc50d0b6212f62d280a1814212f272dc13902d2396c76b4e9b891a3dd273dce9b07ea0fdc5f14d5582ea407a65dc1751ef90bce1d782f2994f0eac630c3cb082d317e2d88e7a917315a42d6852290df21bc45c81f70406318259dcd5319fe1aec6aa486f967632ec0f48c9a8927124c653886f18be07ec58850a5878a1d6429c819685e70bcc20f45c580ba17121c7c38f0b4939ee2b68e7a907720ec4334ca789262c8463b81e9194d428e1118ddca14316c4292509f828a0d12824c35b209142762d68524a13716bc82047d38af2161c3e949b5879638324d2c9b5129a0f1c4d246a18066185c21b469f8d421a7c2fa50998b7a16ec28350979c5606ca84ac5bf0b761e12721ce4306093c6e07d8f1aa127227c200509194de29ec12e8a76a11f29bc549826b14f542363338242a11705cc78750898c2608a401581bea0eb087483a468d8bde1a32843c6e705f9165e2cb85951fe54216127824d20f617d2841c63703c142063718e40a0ff11f4045507d9c0e379283dc1df002d41e631981e0a0cf012c02382b8946b16fc2e0906720f20f0c4bdca3512f541e683385bf0b8225ac5158a23878a288a83bc7e10fda37346e550758c6641ce02581e0a0e319941224f11825e3c42837c4ad1b01) (ReplayFast.packedGroup 6 0x132412b872511ce3ce40ecc1d9137626a424686971d4204443e34257921a2714169864700ba095c5f6458786921ad4047865f1f3614ec3928587127623f44dc82d300ba2b722c3c9bf220e191c788453b94ba24ec527442f85f21dec17980ed0b5e14ec2b790ab0ba6132421784170766161c28585ab0f2e0d7446889c51eda26ea29dc2f90ef60bcc076842f1f36105c29d88fd13720b4c1ae8be285f31dec17980ed0b5e010417c856f2156174c264842f082e0ecc2c3850b0b561e5c1aa88550ead1e5e1d9879710ab0f2c09788551e723db451c48558b7223b442a8902910f00e47c54797876604bc4868a59017a2f8c5a7819b0eae0acc3e68c1110be1afc77f4587920a29747b68a50885f1dec1d589d485f30104097856705f210bc20b83b30a76293c79c8a371d6e3a8451681110b0d14ee097853b084630241aa87571e720f2c1e88a268eaf0f44519453b8ace241452e87251c8a3fbc75b8a2e85e70bac076909d0d6a16bc179865f0a763e6c3ab841f08360d241d9879712160f2c1ec8a37110e293a485c6451a9d1e5e1ec87968eaf42747cd86b505e6197c2d7877b0eae0d243cb893b140d1e5e2b389bf14922974323806309be1c94491873f0f2e28ec0888ea08eaf427429d8f9b0d6a0bcc32f84170eae0ecc485893b8c8a108c61747578a7642743ab8a488a771ad484e82f30cbe0ebc254853b13863e6c49d49c3937e274c32382c71a1514ee1798fbb0d6a12a41d783ab213a197c3bd84111b4e338427c915f13990bce84e86b500820be429d841f05e612a450b893b940e108c7e18d508a77427402082f90ef610bc20b83b30a762924485ca4f110e0f2c51b48878e4a142c09785670b7205cc3a38f4f116222cc45b8847105e395c245848d0872067452280b709f2130229dd09d00820be43bd842f0d6a1d5c211853b1d6e02c43478c0906aa221c4e5453b8846142c26f812f0ace16e45108725185a3ce427c8a391b3a10ec29d48878cfe30c23abc41714ba1d5c1e58a3a8eaf19142b3892306aa43ac517442f8d6a0eac1d784a9080e281c50b8423144227c47e183c51a6d0be6218842f0f7600b4308823881db1d5c07688870b5e2514460877d1eca0be42eb893b123e023c379864b00c22cf2443c2fb128903b60978757058216bc8a28d252006242c52d89c300ba3b843e18db50f66221c526856f2156174c52b84c901d9400e2d7877d1eca175c04786f31dcb3e34772900311f9451617287578eae24ba42ac1730e8e123442a8f4ea007017457947578eae287c3be89d507563f8a7f7c12f1dd628ea7c6c8d11372330602f8af28eaf349466080410b5e1dec7f2808f0eae270c32f8ee514991d5e7ea87569dcb192c0318b3c8b1320bc2c44d258b5e3b6450f4cc18ace16bc660875513aa0eac75b8ea1082e107c08883b30efa161c5184cc194421dec20e83d51826297e1aa89e092471c943a383c51e11228e2f585ef0cb11cee01a81c0861319fc36841d98c8e0174788415388fa197a02bc50d0b62054c3888a1b0b7615a40cf8693117237543be80370e76459c0bd91551246105420588a300ae07648ac87e504ea0d7c3cf41d982f600dc77e887b016a447c00883950f3e0cac196835f0aa6021c2318cc080af067c205841502f61a4c01b8efd0ef6427405880fd0612454c1b682350c82015c0ec4923a2ce067c49187111172228c2d8817b0efa16ec286915505ca0b7c877893da2be2722491c73b18c2459a451c19f0efa287a39dc6930e2222e42b48dd5006e3bf40cf877d0ef616c41d583af1fde12a42038a1f13e228847e183c51a4a1ce469d470b8c8a34ea234c5eb0bda1d4a1a0c52b1bae44947b9425788fa2b720a9c5b10a1a286c2dd8569033e1a4c3bd877d22ce0eac0bd8ea10252095c491840b082a11a4055815304ea438c1ca879f028e0cb48b18553088e14120a9c3ab0b6214342dd85690d26067c3bd877d02f63a84094840b082a11a4055811106820db452f8ee502a6197c855914482a70d240888f8d0c8e1cec45187b30d2613242b485bb0b621c2c85590030926016c0a988c1127a0b4c076500386660cd48b190e28e171434282808f09260ccc19a90e3088e154a1a0c3ab0b62067c0bd8ea10252102c1af900282a7159c1a0815283b301540ec8daf0e6a1d3c385839888d30d2408880b5223e00441ca879f065a0cac194835f0aa606ec0438a5f1f1a124c234865e9247459c65382df033e459c12b8ca70b623a843be912702221dec1728a5f1dca248c877c92f1f770d744d04ee5928a43bc7724a5f8a7214bc3928a5f128e27147dd890ca2a740443dd88b89247303c33f8ee5124545162dd850d1dfa22e471a860f09323eac2d2471b8e0a1c6c2f487349f1b3b9448f42578b62459c750812902220eac0bd8693033e1df43bd80b109f203fc07e80f522a60d24205914506120db43cf864104ae074c15e86b30c5a17a47c64309833e102c2d883ab0d2603d407e80ff09f202c484e8ea102521df43bd835f0cbe06ec66083091172190412b81db08660af42f486b2861305ec34980f501fe13e40948e35061217a4359911b0c8133061ca83290926263c4dc86451981451652f91451289454e8b383ab22a61a4a8b4c5691d521c8480f5167833e1dec4ea892e9edb02f441848af88e622bc21949d5825e)))) (q (q (ReplayFast.packedGroup 6 0x16bc0bd874d0b7614342d28e4d0ade1cc41f084970eea26041cd8675093122768628033090103162d586451ffe03146cb8535113a3af2481c56910b245a2385c0ad0e161a4a080c48d020123961168370917f27ec4ea88bf13e1222e1ad812f111522fe1ad812f1ca643946c185af211602c447382d500be287c3ab8a0691171c9c1dd888388c2205c20048558e620fac3ba484d8e620fac7e748478156229a41ec4e70cfe129a3e3cdc301d51f163bb8ff88f2f074417490d68ba321443e544978e6216bc2dd8e85088213c40a388a70ba2366c24b85a50ec212fa3abc7771d911d0612e8c888e1745a42b4850d0b5e45242f58e351ee6148a365c5010f01176e3bb8ebe8ac71c9c1a7873c8a77191c3e4446186b6217c75588031dfe35ec8248e4b06420c943818107060a376c435433f83a20b9c15a42f389ea36a20ebc64509be1b3a0acc829084d04063658f43111614d4792407f908a213203dc7310d4a07443ba8749226501ce00981d7028e374c1a340718bd238da035c8a722c5015e02b8a1b21361df42d7810100d60d24208840b05e601c40bd8ea10f3e044409180731b663f2a039ca1f142e3f2c0588fc31452281a038d09b00d60bcc1b28349020216bc2b885d309921df43bd80711b6642ac50f89a1067e191c0394071943e450403880738ab6288449189f080e3286450089eb0ac6248a035c1010b5e15c42e9909b00d60eac0bd8ea1024601cc20680ff00e101ce653806a80e344b43cf406b820216bc2b885d321361df43bd85bb00e201ec08f812300d601fc0ac807308d611f42309127143e0b7c0dd89a11f86191c3a08acd03b1118650f89a10c8e1184055801688c306ec7e185db0e16076631d81e080ff01ec091857102d204ec79680ab21361df42dd85af0ae21dec03d806b1b6605a40928101143e152485581230ba6132441e406b80f60404749812300e2426c3be853b05be426c3bd807b024a01c43be810100fe048c0c585af0ae2174c749853b0156118420b83b31cc601ac0ec85048e17176c3a0870b0aa5076651088e7142e27c40ec8a068e83326469681e719711c2e89185870e69176e55a8aad03f22a7a2c3c5e9229d118609281111cc601ac230453b8cbe1a3c0dd8a1f228214ec2068fc3181e34ec68c831b13c114ee8a089a11f86326489a8d2c80ff426c3be807100f6048c2b881690276176c03f442f8926268203fc65f0d1e06ec50f914113423f0c89d913880f701c408085af0ae2174c264909b02ce058c09d807b1b6642ac239847d00fa317c385877d0ef60ebc20384a900fe287c4d08fc30c8e2e4203fc71d143e3f0c19f8587181e191c3e28739085e264a03dc57102ce04ec0b180710b5e174c07e90be80e316bc2b885d321361df43bd85bb00f61d5c3e3808500fe01c4282853b0bb702ac731453b85ca021450f868f02b201c403f812303c6398c3cb8d9b01a2447c29d821d04521d042d28fc315762abc5528aa1154e299c13485da8a77287c3478fc30a7631023e3c10100f6048c12b85af0ae2174c264909b0efa1dec2dd81690a9204ec3e38db32156211c50f883d867e16ac7e18f550e86288480c883d141d1f1e2b881690276048c84d877d0ef616bc2e985bb0f8e215473185050156153c2a48f55016a11a404b8dbf1b2521560b4813b1e5d1f1e2b881690276048c3e3884781563cb23e3c57102d21524091909b0ef616bc2e982e50472070c6b3846922911e5e24b8e628e83166c3a04757831601ea19fca19141623845128f6c80f7095c080909b0efa16bc2b885d302ce058c29e8f8f1f46153c03d80850a0a0cfc385cd9b1d050cfe3be877b0b5e16ec1d784070952287c21881891eaa02d4234809711061d4c2f88657067e3f0c29d8b90867f1c747e1833f0a76161e62285151a990cfe50c8a250e162802080d09b0efa1dec2d785710ba616ec1b0813d1dc63d9c0b4871d02460cfc1d5817b07923adc0809127225a0e541cd859b0b0e1d5c855846b0aa61ccc19e8da5225a0b7c7b482be8eaf04046f4801105be02d22c3c3c907560d8475b912d02f60e6c771813d1b3208841178f9b21f218843998da0867f3d9c091811f06c204f42b881690b5e174c84d877d0b0e1d5c2068101067e012c045847d05be1a3c50f89a11f8644f23abcf6703160d84880446191ca28544cf84611409161e2b8909b1ece062c08f813d06c205a42c391008e8318c423486568b0f103410a833e8a771914503446180c213843258e5c885f0f046a1433f868a0cfc396831485e7104487d4257824a317c1b28163010a00b486440ed923a018445f405780ae286c076892e83b3108c26f86450ab616e40b987471e9e22c445988b5116e211c41a888d1cae122c22d8461087214dc746819c81db0bcc07685af04ae07647f286b505ca023c32f8f8d0c8e311a17cc67f139d076612b82c105e603b42d7877b082a0b9417c856f2156174c264842f0a7643bc0978f390e4a159c0ec453b8ace2344481864706ba1d02217c90d138a191c1ae805d181a11f457042f98d6a3e6c32f853b0e4a0be449d89b90c8e0d7460642f9937e0d748838a490c8a3c4212bc2f301da1ad42d782571fca0be4047865f1dc90be6020841d083e304c1d5835513aa0f544f0425785e604bc2b380ed0b5e1dec17c842f0692161c2b790ab0ba6) (q (ReplayFast.packedGroup 6 0xfcc1b4816300b63c3407782cf137505c627f84f31b3213242d4855f0b9221b440e8861107e239c4d08a0f06b20b3c05e840120520efc34a8855144104061b9871d0202285c02b85a90abe17244318d9710c220046e0886507e6011408888410b52157c2e48863107221846e088e713c2139487e8d790a2a3d6a080cd9900fa015c1f98101031a43fa080c10106b22682080c5a90abe1724436881d07e6170c47389a109ca0b3c61f8beb08021e0c36f83b30cf101f60bd837300ae16a42af85c910ca218c6cb88611002370403e84f309fe05c40808191022201140ebc9db11c2282c1dd890a8203040402b417180fa13fc27984c91b32015c2d4855f0b9221b43da88e7141e268405e82cf01d501f61b980570b52157c2e4886510c6365c43088011b8201f40eb8111142e01162dc850b0a32145c389842513c21c9c1a783bb026a35e4190882f033605bc0b88305008a1e420ebc07d02f6015c0c88101873e2784062c55f069e3f7203eca171b3215cc02b85a90abe17244318d9700fa04440918517084226841ac80c511ce020486284451e5d031627282cf181630fc5f5815d0de2120a03ecd99027a05ec2b980570b52157c2e4886d103a0fcc490819102ce05941cf83ad069201f405a911f08060ff404e809707660efc7a682c107e6170c15d86a50f0629644b1890c80af040450d8733024a16bc4818571024a317c2d785d31d52186c457850d1c9a15c40b2813b0b5e16ec29d402d818a040450d85710b5e174c0eb805706920d3c4ed8c5f024a22ac0164057943616bc080857100ae42c439946cb876e0eec4eb405780ae040450d85710b5e174c2dd80850e6614347268c5f024a3aa485d84291f4614ee7d58d9b1ad23e0202bc1d70a7603140808a1b0ae216bc2e9909b00ae0da43e48661005a287c3658c0c805b317c8648125005a058a3e4c05703ae0da40808a1b0ae216bc2e98db30f92317c09288ab88e6058a3e4c05703ae0da40808a1b213614ec3c080c5143e266c168864717c622ac3e489ea9157435417e41d783ae040450d85710b5e04f47488733818a285a365c64522b9075e080813d018a286c2b885af0ba6366485d81d706b2266a0ebc101143615c42d785d3027a42ec6d980c511c2040450d85710b5e174c09e90bb1b3214ec06286cb137e28ec0eb8a5a8d97015c0808a1b213614ec3c087310ae216bc2e9813d2176366485580c509920f847d48695137e294452d82cf0e6514ee0808a1b0ae216bc2e984fb018a430c50b44a3878e288a0ebc2d50a7503160628101143615c42d785d32136015c36580c50202286c84d80570f02239c0808a1b0ae216bc2e984f709f6281c0eb8a0e818b015c4fd84a31436040484d87770ae216bc2e980c50ab6142c2dc89e1143e239c393834f026a13f427c8a07141e191421d8fb0907b239c27e8a06818b128c50d810121361ddc2ad85130ae216bc2e984c9027a287c47384fd140e3b140628111215e0592251c4a300ae27ea40ac48d05f11b361d681908947040450d84a306b21b341a789e08d9b0d2428985710b5e174c26485bb027a059c0b4871d0222016c3668739134239746cc8a068d9b1cc409e80dd152a154c455846b1d8237a2251ca1b0202426c3bb84a30d9a278450f89f1026a0b5487246cd8946286c080909b0eee16ac4f08a1f077604d416a84011dbe20542c290d5107220f44e444a39436040484d87770b5e287c16a898113e2128c3e486cd140e191c05e8d99215626624c0c2d51436040406e909b0eee015c76090d50d1e0bf48004923940e192c584481f891a20f2399c647017a207a258c4b10b49110e3998442921704d405e819a91af09d488f48998e620f847d448419242195444c410180ae040450d44a385aa19143e441d78b561344246842303ae210441c84a2917f122c428481983a208d2385c4df1dd91b360b983b71dba0662253c28b0cf6129a080c101125d19e63988fa889631d344c0849787360cfe33c849885f3134425941d789c212347d34101921622fc4fd82f9096227ec0eb82f905aa0d6c0978101117e242c3a6817b0b5e16ec39883e10eea1a5486a86a90d62407419f8403073e125c7f5433f89ce204c40c8dc1107e22347bf90cd13a10be62d7890b02021d5c50f41d7820242744734101921627ec45f810103ae0dac19f835b07ca270c60383bb1461075e06e874d06b605ec2d785bb0e620f8458a87750eee1a5449184e705aa1c2c1cf83ad0806206444681d705f21b32385c74d073619d435882550526141452184990b4a2aac55e83f71571040648589fb117e272c08084b186d60cfe86a86b506b61a3c49e410193961ad445f890b0e9a27ec0bd85af0b761cc41f0877502023f6c1cd83070cea12c486a86b104aa1a3c19f85051486126456385a4896305ec2d780b10e163faa080c74d07c21cc43ba86b5025e0e7c1d6868f02021ac42828a4318720cfe33f88d682031d341f087310eea1a541ad817b0ace16bc85486a9067e040450384df096104064e98a51149219fc32284df02010cfe1ad85af0b7614340568ed70b4a45a424c8111014a412419f8eab1cde205c20149cb917e242c50f89c38eee0f947e6493b8ad23aa2491cb150eee287a48ec4e101dd242e45f89fb06b605ec09785670b5e28841df87bf1ce524161aa89d8892f) (ReplayFast.packedGroup 6 0x7f40fc8c0c954f2fb41008be2954b2eac5bc851517412a8631d8fb2953f004c00580d70186140a192c72906492a6e2d48a6789ca172a4b4c5b50b523e72397c72f06d512de3988774896b12dc25a85351ead11864308e771efa21943928131077a1182296c00f00160c4c2f881e0876f099c6fa419982e60edc0cc42d99d3e0b620cdc4d9033621842964903920625a2050c5a1014126661ec899894bb15648534a5981e2430252bc573216515fe267857e94a3038474647cf89aa1f3a320c0ad0c81212e265884a949b009c04447739ef61dca522c1731cee37043a390a48a5b02f426c8a450b9a15ec2bb852d03323d748a3445f88be21b2524c4eb1da5291626c85cb033621824dbc3e51f51232e465805f136d28de0ea823686970d2c2004a2d8ac20d347ee49998ef23f4a3e9c57b1e1d0e5e2b0812f078e1ca47e887d30af60e5a0cdc83f1b8202f40cd81990a6e3c4a46bc4ef11ad249e0888dd6920b241449348d79cfa1732401c4cd11bd189e1ee8a2d1cd9032e27a80ca8aeb108c72c45178062235a27bcdc110723ee2080c88f144102460808090889f3f8451042d1869e0eec20042c3859203aa0b8c0bd133105be27785cc82030d3c2af81350776227c20080c50e4e0b4416581010b9217342bd86c91df235e2080c727026a21844328dc11002217c7c1819b064a1cfc1d280430c52417440640918abe05c41a783bb01221c0c09a889f08021c9c2dc81010b9235dc2e6857b0aea35e43e6885f100620bc39f8325089e17ec31381f10a2d04061a783bb08021c9c09a886110ca3704400885f1f0635e40cd8101064a1cfc0b78043058618a427b4a338f72209a518c3f519e127563aa89d4939b13ac02f8e4e8943157c32289cd09d221942508db881a303448844a2f8a9a0162516c1dd0579202e40587e286130b341844a298e6243d2512c3d51f7d288e2fa8da11d69286639883d50ee52816183810e93b72cd464a81e9196905ae0b5819c93b30de45eb49d384ca2f3a4e8cbad03ca2f1a0d7c605035d273e54d85a4939b13a42e6487f874a203c43f49cb90221f9a4d5c3b71355270e29287210a4d2606374810292db3eb440d49638e4a24cc39f85791f5d24ce3928f08924300d40dd490b86b20d6c48c453b8abe204c40d8e771d2a14ea481c3bf12d922be1b58c1291571b04605489b83de416a449c3f507f22f92434d0e31bad210673d8c14819711040654805806a44623e8c02d13f51f2602d811102c51f1e2e180568f8b0aec3dfc05103c11e4630b86150a451db61018bac8e6704bc6c281948d471bac3474679808e005a2efc01d036514ee8058f4e8a670eec09a8ede8a3302dc0cd45178e2e224c32644fd8f8e066227bc3051bb6072a279c74d008912860888ffa88bf20741ff445d860a177c0da445b8c1606d2212cef30805065e3e8819686c71f1435184f70b1a163c25f854d0ed90c862658dac85b31ab442a407d8abe0efc392812f0f7e1f4c430807d072d075e1ad8e52832713f4349406b9c9a01ac87140918e4e04d419088051d2a395c04841718ac6226c4528dc11d2a02466bc807d8af61722022c6a510a900b6022807d13e228841db87250e8e3bac7a78531116e3a5401685291435011603e80450a1a16e40b889f111ce05cc1db802d1436157c2d485c909ca371c743886110ca283c6e080911cbe3e0c2b6812d0a6614e44f087311d0a3b0450389a10c96117a0b8c07d008a00b44f88a1b02e60edc2af85a90b9221a44308dc10122397c7c181990ada04b429c89e1016e42dc4d0835908a2100450f82c11dde42e2080c727069e0eec09a83250e7e100416c819a805b170c016407d86e601141f9802d0b86157c2d485c910c221946e0807d0e4e0eec09a80c51e660e7c0b68e7108c224ba022ca170b56156c01685c910ca20d44308dc1020202444f88e5f1f0614dc4f08171008a281a0b8c55b09ba3d14211845d0222116c02d864b02c60d8c4d041018202285a03ec9e100fa1e0c51083bf07ba30aa03ec5c300f9040601685c3008a281c26e842302e2278403e810082e316a42af85c910c620e44308dc11eb635e2080c3f30f063e6c61a407d87e63922022c057008a01f42d4855f0b9221846e08091925e02444f8407d86e616a42af85c910ca064c03e892f13c2408c39383bb08c102161a7835b126501f62d4855f0b9221841f985c3125e1efc7248a20808b015c2d4855f0b9221846e0804500fa287c4f880851cbe366429c89a106b2114203ec04500fa015c2d4855f0b9221846e0808593e23e0c4f0407d808a285c02b855f00fa13cc27f89f111ce283c0b983b71b8d01f66cc813d00ae16a42af85c910ca217c4318d9710c237041f9807d21fe020476d81110692145c21089f10906397c31f8efa80fb16a42af85c910da20744f889a111ce0edc1ac82cf0801011638e80570b52157c2e4886d103a21944318d97107221844008dc107e6170c1b9807d0f0e314450f84e3010a285c42f80450a2a2784393834f077635e439f84010b0a1b1425040859b322c544d08a2106b21c94228407d86e6015c2d4855f0b9221846e0807d0b1e040427984ff02e2075c27f84f30992015c2d4855f0b9221b43da886510c6365c41c886110023704022811107e642f42a7857311ce10940428655090a10846ca8a0e884b))) (q (q (ReplayFast.packedGroup 6 0x2e5a5c2c60d0d112e061f780d90eea167c2d184c70a9e06a256acf97054e40ca06ac13b01a90916314866504892a5e2878314952b170c02b868d12c929ae09c8daa9307197c116822f02c525a609c81a09273015c4ae46cd82f61b32420c02d11851bbe02b86ee8ec316fc3b08d6b1082169247bccf319ee1adc67a48cb827622a2225c46b009a112a2efc6090bbd224e2df876121e1210633884b909311fae3f58ccf19da32f23f5cc73190e098463347a783fe07cc62c471f843641e20e6c01d039a38ac0d8440584f61012084c02f02111c5e27185ca8e030f5c20b44bd8aa2069425e877487bf0ac41ef468d87de3c2a2f2c5711e7517761f48d508bb30f5c785415182620d540a8454d869a3992240cfc70ee9119626685cd12d2218222ec8411cf6224c602431387960962122ce0f1c6505fe2ee85e51c8606d2076c0ed1196018c02e88f681db03b449c41199bb612042a687ff023205fc122831308ba41e41b4872f05da295c32f445d852e0ca45cc8b4d051a0a645e58c0304ca41da189c24502fe2ecc722831286df15c42ec43138ffe2e4c5388a730cbe11341b78bc508ba0a0c5dd861108ca1964195810d0625117612d826f176e103c1b4837121fe0bf21b7c65f0c1e3cc438486590c6215ac38f42838c0a00840ac8dca848b05fc3ff824517821b9c14290ca848b0a5c31987eb174e30045488a9316b60084194828f20ea41e422e8e3d15da0a3414c8013007630e46188bd9189238bc22a80e10c1602542568c4b017e1e9c712417f8ffe2de45c08b7b065205fc14141199bb612042a6811916f60914141c7eb171509165348a6b0c660a3c5348a6b08ba38f45c3849d170905fe14b8b4114d229ac319828f20ea41e456a828d053200ec5be8b8d08ba09945c380e1095a365208ccddb090215343ff81190c6605fc141860f0cb21974122907905da295c1b742458c66183c32c86f1052e0cbc1468bdf048a2eb2141c17f0c660a0c54a8a97051e38f4619845d093a30f222ec6f3200e197a141c17f0c021c0c14b8633020e0a541468283048a29dc53a828f1c7a2f4c28a845d06321c5a22eca7514ee18cc3ca8bdf082a1bc43c3857106dd110e38181071c110a3e2a283330f2909166e3866504ca1f543f48e39048a02545a94283968a2e7c5ca8665050505fe147817e8607369c60a837507062f3a179c7ed1b9a1fec22e428f852e041c307860d18962d6c3818295051a0a646148bd91892199c141c09507060924703830482ff18cc3f586590de2313208ccddb0a9a05fc5db811917820a0c30686e70d1a37a208cc54d1bb612040bf8bb7081e1ffc5c982ff05e62f14307836906e20c640a5813d068e04646e3828e8233008408387d50fb61fdc3dc830302321c04289871e85e7376c2a687ff172600840bf8bb7081e041c17987d50fb61fdc3dc8d9d06320dbc0a58d4285e71ffc5c980211bf62f0c0bf8bb7081e371c6e58baf04b62f1c378865f05fa0a4407f82f3168e2ef435c84ad0fa2260c7748f2b06dd05fe3ff8b930042391432f844d088617dc308860f0c1a2eec5e28bc10a2a38dc0bf84269c6f09bc6e5444394e229cc71b8bc7082a1bc41b8865f0cb204f42b984429c6f38dc1b44dfb8c5a394a296c52d0381369e1ba837917a122563328246851f0a3c5d743138be20c4a2a6cddb0a9a1ffe3098dfa8f2b225c0f080550aa515365bf8b97176218cc53d8a790902376c2a6831906660ca471e8be117d21e545f9860f0cba401c5f587ff093a2fba3ffd08117e91e5630581070a2a1c0c38bcd9d0ffe1e5438b454d96fe00843198a7b14f207841b6801300aa052c52b8e3d0cba2fa42f685f70c1e0c4c5f9889517c112066ed85430aa2120419a8da702ca0db20acc7dd0a2a0562240cddb16f62ec47278e4515b2006c3178de9178215342a1865f0cb211342fb86130c22183c5c98bbb09022f1428a842710521f746e5825b04de2edc07f840f05f9394e6f48bc10db6197c32c844d0bee184c308860f17262eec5e28515084e20a43ee8dc705262eba727cddb176218bc6bd8bbb1bd22f04727865f08fa12745de4e4f976239163788bc69c6f10545e34de98dce39026edc22d04362ec26bdc4771af5374e83481b29b8f09946e54db984ca36e26e1c283210d0036008800d011536fe008800d010d36e630281b50faa1fa46dac6651c6536b6198823108120da26d3c33520e936960b0847f011d046608381189b3b1c0c1814d998c1200840d94d95812a1f846c9c0bf0f521fba6c2c5ff036500160e580050489360e1a68ffc9af7184432e4d798aca3b0a093c3c7024d35a61b090ea9ac704e40b48e5b01ee05f60be81a09aa3051406c81a69a9f144c2118f9b15cd225608385150e06046444a87169a87041c08b4d378c363dca24ac495098d346635f86c51ac520c6267883099c3161c720457d8abe15f2555c4e51536236646c80ea954f2a9c5554a138ab6157c5094cb9980e2f341c18bf6996b05cc09a83c10339329e30587d7036532665ce825d179d12c63a685bf096130ae03084e115d12e46855865e966b19dc12c4b0995122a2c2d24acd958e39e47be4ac78abe173225ac83f1cee12d255ec56706b61cf255dc77b033d2ae61b08ee2956b05d47b481a0955f00ac7024aab972e2e6c1038ba4834b05d40d24aa7954e) (ReplayFast.packedGroup 6 0x9ac1328bc90cf6185420781ab023a1bb412d8305045a1a343ee82fc8d1b1bc45ef43058cf606ac08e86ed04ca09ac5e4868d060a1f7607f849d17a91a3633d826b04ca2f2430a840f023a1a3435a8bdf0e3a1e1c0c5901e8d1b19ec3de811d04ca09ac5e4860503561bb422b8203003a016c30a818b0fba084c5d786290d1a19323eec40f06e22c142b98996823b09941358bc90c0a19ec46e861504b61f7408e814b031e062c28d814d179a103c4388bdd0c3623943de899b06d60dc418c8213175e18a401f8f370fce217432689ab889a3dca4cdc61b006629dc3618bd501fe3eac7aa487184d609945e4867b0c2a1f7408e818b0a3605345e6840f029636643ea8df710e20dc2471c9ab129121c611682130f7a21ac5d747dd83161f7208ec2650cf618543218605023921161c583b0823b00cc00e811d03651f7610181ff03d22f5c08c8bcc823b1f6c3ee87b90f46001c226811d0a2610c208bc1ab1089001e0348007022d212e39c87bc908b1a8c0a6811100b6058c4974703889a34da376c8b517411a8e5cd8265179914fe12d8de08a7b2e545d3826717390d065ee826518950c160ac825b0e06182429e863f0a7e2f7c182884504ca103c0c7818b189a0d045c786a1186a212c2f385150dda2bcc2418457140114fe12d870302b21a8c30a818f03160624209851b10e222d401980b5013a14fc46e90950b4a3a3c3c048dd94ea0994548453f806602d404e84130312062c0c786df0dea237c7cd89c30a1a1a4c29f88dd0b49237e7b28fa511ba2c2446f880311c5237e26884e5141923767478782916b30c41328bd290e310842958515142d212e012860905fa212c0f188290fba361228dc51b16f9212e28a8e250c8a2852351c25b0d460562422cd3517bd1ede28a8c348a7b14f430a87bd031e1eda3decbd704ca31023dbc25b0c2a062c38181590f7a14ac3db826516fa2f4c28a867f093a28543798bd48f7b18443ce47b797161824160852b1862179c28a8aed0f6e08b408c81e913351ede89f816312591e7601984331bae10da30ac61504de274a30acbd904c6307229ec25b0e06056429e879d04c618545eb479d98361856373868e8a7b063c0c581890d460d043508c470dce183430a879d219621c4336822f139e29a4543853d1502298428a814d12591c0e0ac825b17ba0994381479d8dce38ea381cc4b0d463142346cca710ed1a06115815d06e1190e0c58b7c8c2b103c1168dc28bbf1e742d3cdf710d5160e6258f9518810c1662387391825056611f825b060a42442c185a70bbe063c0c481591be21a422efcb8704be32620acc18f02b1169e53c825d14d905660c585a70c2e05645d0825d17d1169e5bf825d16f1056630a860d0bee096c01185a717e62e5c5f685e715ba080c2ef845702b1179e28a8023004e02d400885e71b32078c0068dbf089a052c7128a330239179e28a80230fb61f743dc8829023a38940a5844d0111169e12d868f0316449430b861504ba2a9447085a715ae009c2f345a781ca169a2f3c25b0316449430b861504ba2a94470868f016a025c5a280e30b4f2e8c3748bac8b070c14848825b047e29d45e48b9504d22f3c0c5818f03122df40108df10d2217dc30686150c2e2f5c5ee8bd303fa14540d987db0fba1ee4414811d1c4a052c22684571ea62b6a182c43f047f096c2c185a715262a445ec825f04ba30745d3818b031e00c45c58f55016a403c00a80971896445c3408b5b1f16300461881070e06181c28a802311c2046c06f87b70f7a2bb43fb882b21120c147128c41047e190c2f345a784b609b41358261172a29dc5e78a750062062c0c780b51eaa00548078bdd0c021a042d38bca8d030e2c6c445a796fa445c5ee84431f162f4a2c1c25b17922fbc53d8a7904ca099c5cb8be50062062c0c780b516fe3d5400a86810b05110e28a80230885160e0188ddf201e17b430f8bf317d21454011844317c20e2c18a434b859e0d2a2bbd0c9086113ae0648f2a89a73d042a9412386c21cc41a2407f827236ac09185d900fd0be62d38a1680ff32f403f81391b5602dc78583b309d627dc4fc858309a60be44fa44d38abe134c2bb8f75107e211443088b50b8e15e47a7458389d61a344fe44eb997a01fc09c8dab016e3c2c1d9868d1d620f8c06490bd09d6287450888e914122924430883f1d3513ae425858313fe237c27589e88b07160c46e89e709b22b322c1c4d30aee3dd441f884510c222d45248f7d11b515de2af87250b0615dc7ec484b941a238c50189dd13da135421d8f05116a211479044eb89d62b3203fca951442212c03f85af0ae204e47488a16909701fc2f285af027236ac05b8f0b07663d9485590bb142a20c4505407f80fe3d9464342f9827236ac75880cd01a6398c85e407f997a179409c8dab016e321c5038a0f0a0210ec473848d109601fc17c4acf8d761b145674cbd827203646d54c879d123172425c5710846156c2d581391b562974088816500b6212c06c8a0e897b35f41f3874d09791dce812877298e7113421184e11f3630b2091c12318cf047c7cb48ad825e0d6c45646738ce6126262ed09b152a1e020b4cf8102d12ece2a9846d02d12e360c0874d07ce0e6a002c62b0cce00122f0cdf70fd237142f08e3293b72e3462e81f713b52e360d5820313b52e1e5e48be504c6)) (q (ReplayFast.packedGroup 6 0x4740e787e7102241bc0ac8ba8823b08ac2078e1a82271b0c2fc8459023a2d1408982971726085c14f8ba8842f189432685a710e9044e0fb8112823b016c05b8095007a038408e41b38bf2037407d80f301fe2b5c5a28ba3012a00f4361811d823a2ea42568d81036602fa08ecad7168a116408e820d85322e4a0acc6df1759047631481f7023904660ac820d174a04645d041b390221eaa08ccb97081e08b4332811903660bf208ccb97081e08b410b8ba300b603740798b45012a00f411186b50db62ea425680bf0f56204434e862b03160462111c223045a103c0c5898308ea2c12111c40f11c90836180887b17d101a600382610076096c1118069041a08f41808e1517d90c0610f8286847b2e5c5d2840f045a085c24e8ba2842f1bcc07f82fc841b083402d80690446001c130803b04b610145cb86a3174a15dc0b1823d1726085c24e8ba30de603fc182423d803e10845bc814d047a2e641808aa507710c063078dec847b07cc083803f063a071c3f187f90f1608f418045778316088a295c095007a1e22202c20d00d2088c117818b04b600c48078c45181a016c2108b8902c6053428a83b9877224b2117c25b1c2908360348223000e098412d820d045e2b748518aea845f096c844840517d9083601d8ad7007601a45d2825b000e088c1308b97045e03ec106830586620bf2106c06900762e940038261172e06ce3788bac82b305645368a6f172e2b5c5d2840f0456009c07d81ab1b4a0bf4321820d011e022c02581b3119508362078681060901a6111800704c200ec12d8069089a115c229818b041a00360068159850e087c1128adc801b2e5c56b81590456009c00680b4847f15b4291420d80760834351823f00d2114c01d8ba3000e09845cb822308421c745d6901f0826109e37a8786847f1ce45d5420d80d2114c22b8223000e098433d853f041a2b745f580fd047d083610684050e722b821dcc18f0a5508365f9840515e1056607d80ff15d101a6111800704c200ec0348159050e2e5a0acc06904460a1c1118007007608345c98297168a02543018665052a0a645cf8ba90d6e189424e8ba3034a056441087e910b6092434d8bad07720f1420986f512ed05660c581590842109c289871d1549146e20782fd0dea2eb2198c4131759083601d820d15ae08860fb85e6841b00ec034822304b603ec1068b9b01f6103c32182fd004e06ac0e28a6f14da063c0c48dab093a02d47aa8ba3013a0034370847b08d60afc2a983310ed60e241f8420d804e18a412d81f50aee37147b48b4482b3008c41340698446001c01d8069003e008c413815904c2088428d415984c21bdc56e4069800e098401d825b00d218a437680690c52096c3dc803b00d218a431287bc80d3001c130803b04b601a434686ed00d21a3412d8159041a2d1c0188215812e03cc05a4159807601a43468b4502270a5c5c9406983c615dc1118603000e098401d80951b8a1f7443a887710f2208c3d1842702b2085401e80690f12044c3fb820d104f062c5bc47f783162dea0acc1e3000e098401d8b971762056410880dd20da2b723eec1e30c06096c32686b70fba1bb65cb8bb10062083c37647dd8f721ef65c9829917511ee610f820d176a1ce4018900f1789085610a8ad9041a2b5a10ac21504422e4a2bbc6030aed1a360f185e7000e098401d825b0a361a3437bc25b172e00ac11286eda01e2f8c39c8bf28d1b08845a28643804e03ec7b4451b84b62b5c56e821f00622b84807873915e1088e003826104ce00ec33d853d17ca146c0f18221044608345718c1b176e179e31484570c0621ac2bbc67f20a5146e33d803b022e14f221ac25b0375001e01d825b172a146c5e68007179e00c41368dd11791001e28d8bcd086a2f4c01d8b95050e089410f8adb000e190a28dc03b172a096c018900f17ba377c309873917ad112e0118e24886b00ec5ca834184b621ea08bc25b1bcd001e00d81e304b600ec5ca80311792403c5ee8601022e209c414882b0f7221e43d28341179a053400384571c2a2f5a1a0c1e3041e089c5d78bd70c52115c362864c822f006c12d803b172a00c48078bdd0c02389422b8e1117ad026612d8089805606ea01dc67b04b6185446e826b0c0a099453b8bc9022e2b6c01380fb0112103c11582fd03560264045808f14b200ec026804b02ba05842a98baf0a3600840d987bd03d618a484b81ca83671b6c0d94099804e2f2407d825b013202d20d5c04902b6021a04cc44d179208ac07d825b0c2a103c17e86b514ee23740088099013a025c6df8f4d1692056c0ae8161060a1ef40d58baf03b218ec14c83350aa6112c37b818f11bd0c1636d846d0232154c0e281b39b5a0afa0d5c1eb0c5204760219054811306ac351826b04ca2f2408b8adb0c0a19ec46e861504b60c1428d808901f6009c08e408984ca19ec1358bc9022e2b6c0d586a301f60d0404481b310950226132867b0c0a09ac5e4811715b60c140448bd50356127437641b3886a08bc23b9017011d022628d80fb03660d04013825b016a179c00888b508e615dc04441b38a3603ec01388dd0c2a096c08ec0b5031e29dc6b58707023a3cd45eb411d804208040d987d50fee047442283b117960dcc1c48de506362f42182c67b0316185208ec41317bd045e132867b0c2a047408b8642823b) (ReplayFast.packedGroup 6 0x105c249828f039e0cd44bb45238b5a15a46bf85230f451f3e75387cf223243b24cdc67f225d01de03b840b1ac5265e0158e02930707ac65449778e0a1cd24b1c0ad010215cc7978ebb21d11f663ec896304c609a45e44963972e097c5ca47d9973a2f3c12e8be48e8333443ec874119e11f663ec825f18f51fae3f5896312ee097c1368c6c92ef31e41338c6292c71fac667826f1985253e04d8258925b026c18948d993a22fd2244cf970911235e46b88d89203137c21184a491bf001c47288df17dd23960038bd891bf09745d348d991b231d246ecb350b49236667a8265197d235e46b8c8d04ba334a46bc26118d1233e4e482cd11cd232e626841317dd22e60bd839a836722e40d98bb4917322e460681e7174922e60f581f5173522d656b81eb15b1220e02f894e90f313bc46c8d6e90e315147fa485b833e426c0954837872a38b41cd459589ca138c46743038b2a0c0c41b83771795215e2d785d68ebb1c9c86d44c1898207fc1028c768983338c0fd8c80897f1e042eb416b897e130434a80b702d61d72427c3bd20091f2609c81648ab71f242ad484b8d721b045f748499a3a338c1fb8d22871b0e348b04845828a0fa47cc47a39172367c49d4425884a05523a5c3e70f451ab635680e301ca2b4a356cadd01c22d2a063c7490e961ab4063483786062fe2410c8211619048e1ea812314311be63c886f90a471844307852282470d84091841d85321072415c00f011520a651289a0904f0d6c49746cb9c3a1b2c4ad4821904232ba411c5691ee120861018c588cc3144454b460988fa1982179c6d71e29091e30481b482ff05fc17982468ff3081c83547f7844e3812344c6e90d1119362ff81eb0c521932047c44d011d143e287850d106d1f9e01e80df00cd19e60138511012e19e23f1c18b002e062408747dd8c56417c4e5869c8f9f1eec40285228f7b143488847b989ce138c47c47ab80ae24420e6c62b03990e460e38deb1be90e3e1c8838e8e5b1cb471347a383023ef2370c6e120590a3e2a8828e8ab7137c2ad46078abe258a279c565139901ee279807a82a3159c0a844438c0e110a032c5a900c9048e09e81228f4309846da400d8cd20032225c60708951e2e3828f3481431664050438b80560e2a3c4c27d214515d614483a2867f029419f455b8ab615d203dc3eb00f51dce1ee90f68613139c18444a38ac23bda1ffc3bf0945065e16a819707fe14c446b40c185aa14cc200857b10363a547ef4077827201dc060476b844e44623afc60503611ce639c875f1b0e081c1028b108ebf1ce45858ca5041232aa39cc7390ebe07bc0f88b2a8ebf1ce458d81f719c51ce60f681f503e62c820d1c5c10b4a15240d14733899a2402111c3af07ae088c6e4809f166a17040ba8d750a92063c2d247218c0a3f9a38ace970def1bdc35d86bf18811bde5f786b717d91bce0108dd283930b5c6f781c88ddb313c61f86b918991b6e2f68f188da735f42a88e9c8d471ac45c0468d87de1ac406c877317021d7c24046438ade3fd230ac7270262213a2c0c00717dd03ce1d580f28abb081c1008af886431574190883f0b01180e3758c3e86df1df4280836e8bcf0f5c20d45c785aa10022bbc3b50aed0d760a281a68077159c1ae803a8b4f407c80888b88b2b30546d38bfa8b032184890457782e63f2229ec229155d146e30a853c8a07166c2ca855288eb23642e3446787560e5213dc27b1bf90836097820c880b1a1c88143b990221fc21c5c22522310e2656d8adf06f22b8a1c1c77d1d7d0d8e75781c086a3191c26b857c868b3bcc6bc433186aa04c439383bd21be220a18ec3ef1aa90c6e3bb8362860b15c43be8ff486030a7c14e81a4849302dc1d981a4847b1c54389885684470f5c0d242178f9e20bc2c08842842b02f426a843b025e3dac6bc42139d4e403a106c56500be3d820e7cdff154106ce5df82011725055e1ea8344829b1e9c586411d972607f45df411983f62e4a089c5110a1a16747f540fb87ae3a2a079c2ed1fc501a60ba8ab5005e0642032c4e506a100ee02e81730e65006e4248156801b1834369868a800f096c33d803b000e0984034800d022629b4537853d172e1a8c5d0818f03162de40e783b100360e247bb80fb15ae058c0a6892e803719ec01d81130a7a096c0e783b106e6001c0068261172e1a8c0348ba103162de40c78a6f14da199408c838b1eee037407d80f301fe2b5c5a28ba3007a053400d8095023a09245d487ed03661e8403241198076044c33d853d04b6001c0068261172e1a8c0348ba103162de401986651732085408c41cf8076044c33d853d000e09841988b9682332e7c1c18118836707cc106411d812a12b46c9824882332d1404a8b9f063641f41244113801a01a4003826106822fa4604825b0062403c61990a30e7230ba006c069000e0984133803b0cf6096c006853d182e2f9410f8dce801b00346ef82870c3e3642006c1190bf229b45cb8ba1081e00cc0d98113174602d40c781890316027404b800d0a36078c1098b930c5221ac3f3885d023a113432686b50d6e2eb45d487610f01047621887211276270c28485030a821b84263400d97462b5c239800c822706cc0198a6f14da044c56b822b035604745c9804b1e36022c0b0846702b3154c19a81d8823b08ac2078643168a0bf436180430c52))))) (q (q (q (ReplayFast.packedGroup 6 0x99614d80ec82e31ddc16086f500360ba414d80ed05de210405b85e5073e05c44e2898d128e01740314171873e242c201881312ca0efc86e40ed8b5e35d42a285d280370ba400d40638ace0d6c097842480371bd437886eb0dbe1ddc00d80ed0b5e179435a8f6500c6174c2a28dab02e20b8c574898f15de2bb45698663000e1e8c1468ad882e32ba45778aeb15a612b43258a47126e3b9c4be406380c61312076c77d132a1df4378801b1eca2bac3258a4080c7130c2a0858d0ba5006e37a86f10dd61b7c3be82e30ce2006c13d8dcf09060bbc07688d500c503b66e7848312421794076835906e205c2076c5e5127603b42d785d30a8215142628dab04ca19dc5b88b430a2a2dba33bc64b11fa017433b80bd126d099622c87c116aa2d0428a8b5e82e334a4696849d1a4d006e17186f50de21bac36f88bd05de006c031cf6502e223440708b58803716bc2f28f650ba61504262801b04ca23bc0708063095a21bc6ae8c9b051a1be245ec6f50dbe22f41778f6511ab23540b8c5af0bca174c2a08545098a36ac468867702e22d5a46ac459137122f646a877d0406082c37a88bd18fd23563be82ef0406082c37a84591eca1f045b188bd8bca0dc23e0c0e111f919c617186f50de21df43e08dcf09060bbc33889b28f830bbc171877d0dea1bc437588bd1366271c47788d504cb354c64a87c104ca0a3466b48ef96ca2dcc0f4826516ce0a345b448d581c223ca45ec77d0de21bd445e89b304062d141018ba301c212b422c88f11cc223ba45ec2ef0dbe2d743be86df0dea23cc0708c3a8df3099466d465d889a1972199c5e9117906ae19981aa8a87150c37c48c98e66241a45ec5ef0d2105f6086830e827f04fc0be401180223f5a007c00f061d22a604d8ed487730ee434e47dd87721f722f0c2650bc11c862a88a2e88d711ac5f24509889a14222f0c5e10faa1c823b4c049115119c64798061148118d633886350ed21aca43bc05f12311ee66648d1f04ca31f23d3c4ed0f7105363d3814d19511e9e43b81e90f4e31f243bcafd03ce2c9a410c82110ee07ac0fb8afc90ef321459781e9195d134e2e084d290eb3d046d541a99e8206a2235c46b16a10e4e1c9870d062d1f9e04f804f81b6013c7004063919222f403188f4809f013c06d464d80be26e22ffc7e9000911ae06f8ae282b3012c01380fd02b110ce2268504866b113421941cb88ae0cd2006c25b001906c6025821d11a900060fe85ff0c52193443a88771bee1f5c0e5800103610cd600f85fd0fce40bc83141ab866a154a0acc1ab011611ac23d815891ab009c07e907e8ea713943a948838d6e418243ec1e31c0521ee82588728ea7138c47d40b584b602d239ac0272285164606483ef0b210bf612d82fc8cef19dc48a8061121d19de02e8882868b04c41a6834507f913fe27f8962847f19dc3a941bb8fa225e20b1c007183902263c88734806b02240dd803502c5084e2b6887b042608fa2adc55b14b9094e6d082528f331c9c1a7873e8e8b1d1443e469784b609747e08b9c85ef1a5c17b4193869e064a32bd0070cad094e129839a8dc30ff43cc8abc81f303e437047dd8d7a41ba089c58b02250a3e2a4828e86870f541a1459380663bf2050c5930141144e2898c728f9f15cc5d947c5889a353a30ac5670c291f0602d89da841b135410647bb928e399c49a469f8c761a7a3d1c4ad0fb912f61a789588303060425e46a3962a224c44c44cb8e621a8a246c48d0995045674f8774818f031c08a479580ba2b82060c34d0776030238dc24b0e35132e2658f488e7339fc54d44cd899a40ac7c385ca8e6b37c4345462d8c5a0ae20e7c34d039d1c6e3e2910e8a470bc429145c78e620fb484f448987de40cc24445a787de1a8c06c8551034d112e60b8b83089630822bfcbb117da07dc56e454d8ffe0a2a190c92b064224a2298ce470b463de2297c34d0f82360a291c6870ca61bfa25ac8d501cd12661428c4c86870d841a1445f8d8a30da217d0f30a0d05ae0b98747078a05aa0c9c55f032510767e2816e87932914430816f0a6214bc7754127824e3f7a0abc13d06c21cc40ab83d50ef2107489442f789ae12d212bc72706aa439a0e7c3bd0ac20ff40e7854c80ef158473a834d00ee04c445988b71d563a540aa80e50b99073e2bc896c832705bc73e85c6824f0b5422f408d85aa3bc203bce75069a3942026c1930ad216b409387cf05d616b42b48859032645a412b812700ee2aec0e782f71ada0234026871b1b5d0bde0e7819304ae16b476c81271576197c2b4850d0b7601c438d8795085d073e0c9916904ae16b434984f90a1a16ec0e78e351f560bda0e7c69301fa095c2f4819322d216b476c81270cbe1a4c27c8abb0ad214342dd849907920eac0e789a084af095c2b485ad03261e8c2f685e91db2049c32f8077157614342dd85230e5e1cd43ca87391341148e34984f9157616b476c81930f4617a42f586b3127616ec24c83c90756190407a911a893317ac286846905ef35ac24c81870f79049e34980fd024d095e07e8692824f064c2d6806d05ee3b6429182390f7602c42d3407784ae15a40cf86930b5a3b6455d819300ee13e42bf83611442287c4b28a07141e049c4f0457f832615a42d687cf1db2148c2bf899f05d62a9a2bfc19315761a4c27c8a21141e15a42bf8a06839f) (q (ReplayFast.packedGroup 6 0xd242b8806b118e262c4aa8d6f04a2219429c911480d704bc055832d143e04bc79c81730b6212840358d6f10c221946e08eab1e1e06544218ee1076602dc4dd8a29138901ae2d888fd121a39342df8731114e01ac8b18f92865b23b44d4832d14790d8e1a9832b06be0d8406d88c1123e250c49a8917128a0f2432382d3128e0ec405585bf0e621b6c32f856b00d644321a9c32b06be0d841a4892f1436259409783531e3e268402e88e686a723844df8a5b065b3b847568d6e865701b41b683af0656405c62f8e71024a186c0598f7314ae366a195c3bf06ca036c05889e105f20cac2af8965143e1074473432b9326275c1a989ee861f3a4c7f6830e801f003c1b1432192c23452128c55f0c8e3c1c0b741858dbe152c56b82091749036e1d483cb04960e543b882df01b605ec0c8810b01661e7c1b0832b065a0ca41908feb056a014c6d74015830a005412840db81b60f3481a903b01663e5a06dc0db00da0ea41e5859704960b7c23380b10b120d84195830706520cb415a80b322860c8402985911c322a7c25b8057118a30ac4bf45918796092c233858907521dc40bd830706c23faa2b8c057131112de02b895081b70ea41e5824b1fe6119c3b8874f01b60f4c2b840db87960ea412587710162119c86a82df0b2e05ec036858906c21dcc195830706520cb415a80b3096e036c190841b1fd61dfc36c86dd22c644142a18ae90c9a2342190c24b2215036e1d4824b05be0f2c2c4846706521dcc196830706560d8416f83a90796092c15a80970d2a1dc405890d50b2e05ec20d8feb0efe036c35391630641163e02e80e681b7092c88782b50d4e036a2c4c3cb0752092c3b88ff30e9e119c2b8cd651d41159e2d4856689474384251456789ca17122acc1f115b1152e36f81fd03f62baa1d8c3b1188d150e61b8bbd03e22faa298c561025e1e6c82240c7818e2882274c01310550d5669c837719b1097635b8d02838b095c0e2835484a3094441b421589d219142be41d589ca085208ac1d5054a045212bc13104ad056610c81588003097400045198ab21c2a03bc3bd00ed031e17680c686ab0d543384085810a241226ac1e90bc1133606e87a6839708240e544c38bf2220a25bc0f10e690a3e2a5828e895f16a4266447580362f920e6c1e90399101e2d6882287871d447db43b1882a2fb21acc55906b10d766e0851886b304d4394850b0b6e3cf409a850b02e6156421d882f0b121f342578cb4850314545f44217876a0d3c1fe42158b5211d2106c3ed06b9068610381ed177d04b60038c4c818f1de4352899907b23f3c063858f0a8503b633484b68037006c2e1812d1d4a0efa00dc01b0b8624e40c0801b803603b40d08591025906861c3812d0036190c7cd909b002214c44fd836b140e021449781a10846330447041a19652017c473412d8342006c7fa8545025a170c4738057209d068613d801b1fea05d42a281a1019204b447341bb971e1edc628412d8b86015c096801b1fea15145628964825b006c84d812d13f505c602f891c825b04b40b8839f037505c6096801b073e170c02b81710c8603744c68a4f00223302096c9fb0b86015c413801b115e39ac4b240f7859622b2031c965140e018c50740ed8036067a050c9030785018e21d84d50b6a159c09780bd042a08344508737042d011e27c8d48803703dc4fd801b008e03dc62e84c300c60c741ac401b803603dc031839f0fa225941ad805b01da0ecc1fe88171d56392c09680f11b55018e1ac8a95076222ec1cf83b100c602840eb88da814302841d888c280c70e7c00d805b01420a041d883ad1186018c16588d28763170c1ac8a9501421eac14082d50142006c02d839f00c62592140c047143d02862d78359152a028474c80f7080e0dac1d888e71d32021414044078b5e0d6454a80a11d32011c07b89df06d6021476389ee86b30d64023c0470eee28821acc0f70f0106060168964808f03dc3e8896500fe1d5405380f7003600447b2878080232934008800b008e21d207bc77d143e1dec51084070036170c0c083bf01db069407b80ec83030ebc1d5877d0822104c0c084a906b20f4c2b8467794be24ba2b8cfc3125e233c52f8ce486b325940c5c9d5125d06062038f0b070d006e0c0801b0cee0d240c585711d6224120c5c01b03020d6200dc3af080e19dc00d84a9143e1bc47e1818b226d1bc62e1892f1e160efa2b8c5711f0919de33b818113f51b7e56e8bed04062e5a369c94d12de269a053c0a7015a032443a43c3878625ec51543ff8782301a044c50d01110f0e1ff83c28cef006c2088a1f075e12a449e43c3878625aa338c7271e2d13161ab8794898700b4488418183020fcc00d8c5c8347096c1d8418187e6006c3c08387063a0602050c1750e9a0f9c36981a3014206920c0c387143e16bc2dd83f31d320dac4138a8103020fcc1d8836b104e239c140c2d505022f8a1c3c7c712c9006e3be801b13f50d662e1893884cb2b745f4845717d9006e1ac807f0eee28841ac801b0efa099428089531e76040c0768545012e02c405683b1070e1f8a132c77d04c9109675c8a2682e3209c0b84265904e0e7c13283ad02e1099641383b1139239ac1b58264877f015c4b243598efa09ee3e8896484cb2f8c16488e68377209c3dd41719cce27c200dc01b0dea09940b8877d0375) (ReplayFast.packedGroup 6 0xe7c0538eb11d1602141d983ef126223a44f1855f20321b841a2852f0e22249c50441d78316157c00d839f13f62594510892f06b63f740eb89e11c9227c20c5c755031615e44fd418b92ca0eac0c5457992ca288403e892e835b00740d64577860e005a1d4c06d083d0e663688e550b99097612e83990d8a0ea2064c0c91e4d0c36186892e879b0f34091425b84b6253a1afc25b06bd094e12989c88113096c0444015802a27222b6d027139100ee01d89c88667096c199455b84b63da22a8c25b1151153e38d89c8893312644e4454d8a9a2722291c5231391101620289c88a97096c490406984b601a2253c4a7139114e612d8dfc8a331b344e4431384b60c4a27fc25b1e8d137612d915289a3096c88f44cda1a22722255c25b219d12a612d90888943096c6ee44899fe22722233d0851391113e2cb89c88877096c7e143a384b60e8a21cc25b2021107612d8dce8817096c6b34289851227220dbc1b71391070e12d81c284eb09d44e4427d84fa2722142c285139109e613c89c8816702cc4e4427784ee2722139c273139109c613889c8849f093c4e4424d849a27220dec25b037906fe12d81be87ff1a144e442f185e22722171c2e313910f7e12d868e87af096c348425984b609620dcc1b913910f3e34389c8815302a44e440af815e27221e6c3e302110f1e1728324875b3e5c43a438d87ba44c21b7cc5d0f0d0db616483a108050d966fb85fe86c306348ab435180762724026c36d183a2e741358be4808f0d446928cbb009a42747cd83830b8600ec4e4867f09be0d8421183651066191428c843b00ae1a3c023898486cb20e44804361997601341acc5c300ae261a1a8ccbb213a1f1c4af434384de0d0c59681e716250d0e0ff81e919590cb61018b9a84030cb41008982865b31640fa8c7c865700ec49643258076379a125c24b13910b7601d851b13910a2e226865a820327c40808964850f006c50d418f895200ec50f8fc3031e0a1c6f08ddf0c2601b42c142238756088a0c7c4a90076272450f8fc3031e237c01d89c9211e2a440c4418f8076287c7e184a90582232a0c4c03b0756372404d8189031e237210ac8ff042a134447f88c8842b294c272873282df001c61c408d811a05ba109c2dd1391067614587eb139102ae05589c882d70c9409141579fe62722091c5af003640c2063c0c713f601fc0c040cb875a2722058c0b11391031e091834906ca0d844d089e10196286c0ab807f12ca00d406389f1079e13fc5108a07078e192c19641578246032c50d855f143e0d844f083651342191c78088a51d2a4142065c12306ca268401d89c906de42743478a1f1246197c503867f133603fc6dd40c79d76285c03f896502ae286c17c80c70aee27ec0b58a1f02460d241b289a10e4e08541a88a070196283a0b5c2fb2035031e1e080c71441055e03f8965078216bc2f28a951b6613e45108a07141e16ac3a38358824700d46b489e11d76285c03f89651e4645941d983d913e2288478288b11166365c41a80c714360c1484e8a1f0ab6281a063cf05116e22cc45887290e8e04d450b850b0b720be42ab8fd9105e13240ce843902d6283a01ac3ab13e201fc4b2801b143600ec4e480350a1a2ae480b856d18be16c4092821313c2186c1e08e35221a3eac7f087051442031c2df83d90ede3d1c1c6841311ad00d61d589f10036286c17c807f12ca284c1b9803b111e172451088610b7e37047c189e11d82048c0ab813d06c21cc41a189a1082600d4553866106550b8617089c8872f09bc63d4163872e058a1e5d0d513910f2617c85ca81430fc40508be6878b001c60e8bcf0d2e2f9211bc36b046d0c960178488839f20ec6b840778ac201dc230900a82d71d1c394816a833b395c09a8173033a12ac416416b826a05cc45f816a82ab1584098834d039e0c94782840102aa0e94405889a877f254c32043b19026206c41f8e9520ad0e66160839907510ebe092903084bb097467f8d070d72342212ec25d0d861af4686425d84ba34021d4cb3b0d821b1c6ae43998d7e1b246ac43978b02097c472436d86da09a41378bee86db2e5c1368ba686c72fd41638a1e81db2f8c1048ae0811316fc04487910b4603b4345435f8fd6026c12c8b350d522152196c4dd06590b7e16f875311f2137c483432d8e4a157c2be857912650b7e27284cd09c2292a129c0b3108d00ee01d83af065900ee01d89650f8e094a01dc3af00760b7c380430d944227841cb896484a70b7c1d7803b082e0f641eb857113c2113c4b24015802a36840c1801707320c3412943538b8e0f7c44c432d8076452a195c7cf0cbd0bd61ec83fe81b707d45d8403b80da0cac03689a10162259419682f50692036c01d836100ae0d4c097856686a73dbc4a3403b85ea0cb406d81e306da00ec7b78a2081b7036c1a4835306c224d4097856700ad0d4e06d8a3f144e3f8402b432d85ea243439280db11da0f143a381730eb222dc72b8f5f11d60d8478788c0807700ec182857085eb0ebc01d82f5203500ee1d7803b00fe0b7c2f383af007602cc0558113081635d42a2854f0aa2134a195c3d30bb20db2035c56100ba1e6c6b7403b81620cac1af89a1065601ac19685af01b6239c4f8896506be00ec05e8a1f0c8e0b4c1d88b91141d0cb61b082518b861eaa035c36306a60cac1af83af01b6))) (q (ReplayFast.packedGroup 6 0x9ec0c0801507e6029c2e18045006a01fc032807712161e0c1f482e9146233e203bc065002a0fcc05385c3008a00d41fc83fb07d21e0c6974065802a177400a81751e5202dc1f4807f07e6029c022855f00ca24c450884d9076217344308865107e217c755807713e60db417184af102a1a5429b85350ace392c39f89a300b618fc14381d104ea0ada03bc0a70b9a21b43da801502ea3ca405b80350586039a032c07f014e157c00a81751e52033406980b70d6a00d403280e715362184432883f1cee217c7be89e9124a1c9439f873d091a12bc40a86250e22279c34c853710d2159c11e89ea80cb029c2af801502ea3ca405b82c903a900564f0801504f60b2402280a700ca01dc1de853b05920ef41a7840080ef259c2af82d080cb005413d82c907e60114053807f010a157c03189311fd228246c78a1109b21734436881d05e1018e1de84011026206c73b8e95201639d200ac045014e018c17f89e101220cfc00a80650336259c54d90ad077604d41ae886080cb0054048804500c6029c4f0833f1fc20c8c18d4015808a029c031809100fe157c2e6886510be278419f8861100239dc755886d103a1e6431f82e30e5e01dc01a8145126201947a581c51346016c1da80b304ae08e40eb89f303a606e400a41458abe1734436881d10ca3aac4308e771002051203bc07f07660f8c1a581c51e0a01dc49241c593460714498409193c20bfc053806306a602444618d8f10050d4e27280a685ff2784053804500c6441417f431b814e2a6c431883910c239dc7d08e7485ff0cfc510831b05fe01fc4b2433f91d202445638461118601fc45d4323877a1ca425e855f0c0e16a4427874520110c6e503892f069a04c427942ff9d96218454d419b93c6259c50883bb03350bc6164840113c20ef45104155984631341378bac828b1ca41de875b02aa24ba073c3e902ea15b418380b31089029e0088a1a80f30cfc49f819c80c7029c0c04045808a286c54a85db06361ddc1d585af0eae24bc03188e6808b060403f8079008a1cba03dc3a113e101160c080351b1606041fe88e709ca27c41f68145034e02dc03c834907e601fc1b88ac710da20743da836d05e21a9402281d121b20adc28b80e700b60a1a03cc18100f20fb40a281a7016e01fc497856107fa239c27285cd10da1ed42c7807b134101e60c0807f125e158403c89f102ea00d44f0834d076a0bfc1918d131566346c1be837b0d1a1194507432387de0602188c34d1d990bfe0c0807f125e278403c89f1076a0d341fe88e709ca0fbc18887490e56411c7c88d2080f3060403f83fd07e600d40bd874d171a1d2c1f3835305fe0214473892f13c2157c3938fe909ca04c450385cd0d4a0f0c03c865110c2219424082a305222124400885f1d560c8c87389a087fb0c740c043d58f5a13dc3d743d3832200bc26842d1877604d444f82d0870b092c1c243cf8b521c5a1d7c03b09110c4e012845a81f716c41d74069862600ea008c387014e0f3c4738123005e0f4c07d806913f6048c01781111eca00441fe80b707aa24bc02f87c487ab250427083d487fb05d44b4900d10e90f6e56a887481f70eac091802f1eca1a4c37486f501f6006c055809b09ba06721e9cc6714d50eae03489fb024604442d7819f0baa175c8208545099236ac05b83ab11c20f4c4a083d580be0d6c25a43d3833e0eac7b28a0087570eac1e7cf65140d0eae091802f1eca067c218902080d316bc00d803b0efa21c4034439f83d62c3a112c22516390e3602c8016870b0f741c6857707290d8e00d851a868b1ee41a28c6504de332a1a2c26304ce320a186c6ad17d62d5c06f8ae885eb36a42748d72859f2fac5f7849d17d10a1e40c836b047108067348201050e0d0c0fb820b18ad0a1e1a18e6915f607d457a42738cde18341eb423b84d2324a112c2691601088e1348c90812f2b6456e81e515ad014604b8051002d085e0c1839c83af193c51b41a394ca298c2d24195844a02620c7c4b90ce50496092871c831707e459041898a3a1c720a5c4c10296080c6384125824a0dc20a5c2090981043e1e7869f080903ee09083ac811b139c50f40799da226da01ac287011a0eac4f8808d006a031c03c85bf01f6043c397867715020622087c03b021e1044207806d134221341b1410f87aa052a07dc0c701f6259408783d5029600ec207806d064a237c7ea9150829744740c7410f8e5e278433b82f481f70f4c1ed8ea30e5e03ea01ac079011a00d44b283d300fe0f6c751872f044603ee0be8677197100d607d8035011903ee0468079125e239c07d85a9208903ee097817310c221946e08eab1f0644ac0ca8ee113c2283c05b882880f328844f8810f011a03ec4b28f51031622dc55c8e9505f201e2087c08d006a0c3407dc9f1144202341e980fb110a278207dc08d01f60be2046c08d13f5032e0878016811b0fcc2be814b03ae032c1f981a30afa0e7c297855f04f6023450f89f11cce2884294886110da201c41f881d07fa100c10b83b305820b3c4f089a1028a1cc42658345008a1a940e88797141e285c3a190d9068e0adc05b84d905fe08ec1398385046a161402d84b30a6e3c7a294c55f0a51032e1cf852f0abe09ec06582c90806206c74a85288afb060403f892e84f70fcc13d8579814e239a297c18100fe209a1a2c0fb00fe) (q (ReplayFast.packedGroup 6 0x32616d87a081870aac15481a6813f027c6b08d5f0d76342a04fcd191a1e1adc3628d1080d33ae41c3401b8036027a020c0ab21c60ba200dc03b0082382c003818100360552020c0070036010401d811705ca0ea2020c181000e01a40cf85af00364104089871d0c4200540204069833e16bc7f28f9a8083001c0cf8fe50076006c2dd865f008207cc034851a814b356c6ab86c51a09028e5e0826d17610216003878680d317ac03480a3014a0e3c2d283d908d101965688acf155a1adc558404d8bd606f2003c007006a00ec064806503020134018809b010a00c401d81b90c3a445c020843480cb001c01d803500ca10e40e14065832a032400380350302026c0328417030e00bc01d804d0682152c2558041041e363409090e301a60aac06182f080cb00ec0328069081601320cac007007600d40ca81c3830201320cac0c9000e00ec01a81950076026c20b80690bd6009c0e141919b7a06440858fea825323dc09486c50d7634f2094c1291a7509766d8886f0d6e09ec5d3421f965640e457d417d807e115c00f85df00cd04a635f8d40824b3b443ba40d1867205f2053c015143d022600a8786809f1bec12e8a1e808f00d409282fb008e1c741b5812902421cc41f581d105be013c16e82b7056a01cc35880c320b1013e0c48125008e0bec1b5871d0a1a04a409082df009e0fac28f8035014e030c068843901120d7c0c3809b0d45029e0c4812505f60dac38e850d0252048416f87310b7e029c26880d183a20fac39883cb099a37e41a3404f83a20fac39885bf0f2e1a9406880c3009d011e092871d025200541098e3509fe087c1738035008e02d217fc507042a30fa17ec8a7068d0bee38e852118bd0be600a82fc85eb2afc56186b715810bc67e58773106d0a1e24b85a4813f005462e404f809e027c15b4263850e098a177c21120e50bb60689113002d0bae01a819085d3064442c8d9a85c703446b942df82ea211216ec3e522b50b4625683b883ef07dc62942c9806644b2161d07b14450a461488ca103d22c5a148c20303d62c1a143c287196207a4598428784060e7a13dc20303d62c4a131c263191509be0fb8b9284c7316c0fb8afe84b30ef41dd895684af139407787b310ce2a6a11ec4e5136106e601881b8847319d4334819c840300d461141f38832001c20b41df9bc60e920ebc007084d07561038e12838b02ac00b41b9838600ea0d9c32920e5069601a87d8830300ec0a6c01507bd05160ef863c81cf082c2ae40e1806a0242064c007006a00ec048c0c90789011e04d851a808b132410a8da905bd001e1768a1f01ce011426482e505d600ec02386b9000e05140d282930522038426d84ef15de295401382f4808f039c022809105ca0bac17684150076011c1ef8c0f178205340c081e709522e9a0d2c4e31211039e02284c901220b9417582ed082a00ec50f81b30cfe234407381a483670bb450f84e7008906960a685750365011e2ca8a1f09ce2332022c0470089066e5ea8c1904c62e8a022c3c7008905360a68c0e8303303c5e081f315d905365e081f518810516149829116b904065d18c3904de3062079c5490a8e14441c640d38a82151402c404581a602441758415082600ec0228551029a0d0c5cd8b9303e62b5a022c2ed143e0bac01d840d01a601141728291034a12dc896803300320a4c04882c10abe19fc5d38bc116b6312461883990bfa374a073cf630cbd034e20982dc8123104c023828d00760f1c28d404785da0602022c0450076006c0698101012210541ef8047068a13442d7802f1d420b94073409181a6011401d801b01e610640238ff50c86215c04885410a0a05141a240f3833e01040808409008a00ec023864301e606e4149819a8373011401d804710ae190c282819f00823fd42a08101081203cc2d7801b216a02d401781910b42131c148819b8cbe006c2e186ef193906061ef803a828b0cac15482a709290406022803b00360402069c0450076006c069810187be0132073c02707be0a34073825a81e70694091802f0ab5034e2d782e5008e00ec02283df0692006c069855107a6026c146817b04b2039e45182011341034e01d804507be0d8a066c1090245024601d804507bd01b6337861907ad01963378068802b01b40488065002a00ec01a80c982c60324134825f087e2e52064cbc904c610fc5cb4091802a0bb401a8065002a0f1401d406d85da0052032c01505da0054048806d0076045c00a803b00ca031e01a804c80cb0054048806d13420054048806d00760e8c06386eb0dc6019400a803b01ba15440c240c7802a00ec337825b01e60052048c01505da0242056c99d129226447f089a28123005401d8035012200d400a8351002a19bc1958015006a105a053c0d10fcd024604d8031010b31842554015802a27ea03bc8a71e06005a032c06511ce005401a82ef00ee27e42af87d112ba0efc2758f1d01920c746aa82f921a6279426489fd076640fa03bc8e705de019400a85010fa203244ae406591ce0bec01a8065083e01b401a8ceb05f600ec08b8741136a0d42032ccbb00ca1de41c185710b520402032c0350706031c0bd8cbb0ae216a48b2834900da1cbc4b2892f00ca128c0a081111409019617d803b0a62016c056811701862604026404585da00d43be8305083e106c1e8872e802b) (ReplayFast.packedGroup 6 0x5dc6cd8105010a028a082c1a5016602c4029801b020a014439788e7046643bc1fe8be2820b006c0d285ef0be60674202805304720ae40e98ce1025e039c4d040cb804e419c6cd4055834a06740dd8054814702cc05882ed05fd01562f785f30bd60b6c0298d650a31014e0ce80a322a208e41ef80ab0166094c02982b90576076c0e88337038a366c06582110209014e051819d07be02cc11c805320ce19e48268d9b037637c2029c0a3033a0f7c059915100aa19ac33682391d62052c0e282e300a2014c0d18ae917aa2fac61d8ba3177a07ec1b287d50359068e52182150ade0fe20a5c0130a2205dc82c85bd0315028e0ce81a507fd01560ce805507fe1ba40514055833a17cc2f785eb05b208e48a8805502960ae40d180d70a0e14140f986428347454484c83df0cd619b40598d9b0315052e0ce83df016602ac8a890990cda08e40e88417029501560ce83df04a602cc05585eb22a2239c2f985ef05b20c64335866d0472151c288850d038a0bb435081db20ce016405b81a3014e076c15b83b305aa01520d1c59d0b162a8c54e8ab11552068c30581cc882f19ac33681db00a2366c288818b837616920a5c25301660ae415d842f03b60cdc00d80cb020b021c08240e78296039c260818b1605105661c8c3b0d762faa061cf410185104e042826a860b05ec1824411967211546a643c1876a0f041df411585420452207c09f014d103667d845719fd063e191831d04120242095c01b0255027604e818e881700541ef8015037a19fc50f4409890a281a201c6e507bd0b3616680a687fb029c1698402822f103c18e410587fa00bc00b810b020a438c47384090aea045c3ff88050fca0e44205840f01be2d6c5a48b4d16b22d7c33283790819103e56d838715d62bc45768665081b1b14044440b95ba2d2c5f48bc90736007c2958ece8813239c082819d0d4203842048add16962f845e4839b172e00740bf44098812037c5738adb070e2b5c012860b1c4510265698b4503f6029c201c2d5078505fe04a817e87fb026c0b180aa85fb0a9c17e43518c5207ac81b434b8e6207ca0b1c16303490cae19586c70d720d2a195c32b0d760d421fcc69311390ea61a181fd01210d4e117835308a602420bcc17907520baa0bcc179006205ec25543c784de34e203dc07b0755015605383c7106201521f9c457140d01d603a8a0687e311045034201800e08021f4c56f140d0bde26b82f710c23cfa044c60110fe1a0a003c00701110f9e00389a4808f001c023423d800e08f21b7c00706dd028600380a084f7001c13d43e3800e12fa1ecc0070d010f4e0038a3486d3001c1b443d1800e26c217cc00705f10f1e00389f6878b001c4d643c3800e26521dfc00712990ee600389ae8763001c48d43af800e27921b8c00706e10eae00389fa84df001c3c24237800e0fc202ac00713f90126003804900aa04ec11b42039b62080c13740358b6200d20ddc5b1031a1a8400a91230e320eac00385af002a1e1c0dd43ab8b62285a1d4c14d000e16bc00a839d0f0e31321cec43b014d019e07080c700ce145a040c081140d0d9e6238c3f08a630d21aec0ab016621e405b81a880f302ac03c431186223cfa1a2c2d5014d071605981c4864b0b5443c4135826a15841a6909285032fcc1408b7e828b11240a242e5865238840f041a982ea06a2065cd9b01950b7e152819c85b705ec1ae4181815603640598874825f001c1b3403b825e35e2003c0070075010600a877e8077010401d818102a909ae16f82db04d60d1216dc2db193d0b7e16f82db1a1d0106020832482c715d40b14041800e0b941ce4035806a01020c8c03503210e8e01a8820850f00d41434239806a08e21cfc03521f50ba601a82e8820300d40804385806a0e1203cc03500f1085e01a8216873b00d41d4439b806a40f207dc03501f50e6601a915a861f00d41874397806a15b21cac03507850e4601a846a871f00d4258438d806a15321c4c03508950c0e01a8302870f00d41c44113806a044a1c1c035094d0df601a862686f700d422e436d806a345a1b5c035075d0d8e01a844e86bf00d43b8435d806a368a1a9c035182d0d4601a8d30869700d46774347806a307a1a2c03519110d0e01a8b9c833b00d40ce4341806a2fe219fc03515090ce601a839a865b00d4597432b806a33a2191c03517c90c7601a8ae2863700d46024305806a0e7217dc03507290bc601a8b5085df00d469942df806a33c216ec0351a5d09ae13581bc84b7255402e8916809b013412d42db84da0e5a15ac035117109ee47186d2845f00d460c419b806a066a09fc13f053640ca110c377063e0e4210fc0fd0aa1049632990d90249084673190c6841f1d9c0f9c0070f01072e00a865883871af405341bf894209d20dec035183903d601582ef042217a40df40a3806a1d02048c0351835019e01a822f087e019c5f28c1b183a1b140534067806a00c4048843f086a078c1a0822f01ba028c5f48bed17de06f407a80fd16962b74132803d003e08840338bb10f4a0a9442e84c317e106f65f586c3014d028e01a8031012210fc21a81e3068208bc1368c311882028c61c817d8d92029a051c26d01ba03d407e8b5b15da05f40e580a3054a31220b1c03502c5055601a81548297052c10f41b9981a0cb4570419585622f1a069c7dd0fc1)))) (q (q (ReplayFast.packedGroup 6 0x2c20d8163018208140fd8e0517350306569831d03be090205fc127055a0abc0b18373073603dc19781dd01820de418d82f101220d1c10281f9012a199c3f0838706861fb43f787f10ff61ea440883470aea06c40de822f065612b4071869d017e178c6ec40918636081c04840f7824e0ab407d801101ee0bc41bc8b4881ef03ec09382af02c60dac008839b02620e1c06f8205041207ec057810302a22f5c5ca80f7179905461bc8095063602441a3834320ca18cc2c986130e761dac3f6865d104a0e22098c01120ea04c44ec80908263004410381fd02622f341bc831a826341d41578163002204c41bc833f068e0564069822e82632e5453a8bdb0aea056435f86fb143d03ee093816300220e6c5e582ad01f62d32093c30302230bec00840fb94fe29f407d8adf009641d48418bff1806034c1038bfd02b22fda07dc0df040a08240fd8bf717fe2e6407bc6330c261cec14780f681832d345f082a102c60304197907315be037c05840f7825e197407d40c185422f2c5a68163055e300c3f087e90fe62f841a08bf707f61fe45ff83c306822f841fd8bcb169a08140fc8adf173206c42ba8bfd1802038c36080c8809b0a8c060804b004e0134706809b002e031c1088087016103065a68be115be037c0268e0d018e02c203fcc27173e07f45f3407d872e087c17d406b86ea0042031c5af0261004603f83af00c6004400a8a1f018201aa031c01500c6004600889d680c7287c03f83af00d63d6403182d507d2256c2d7835b0246174c08884c902a21f0c75587b3102e03ac124840080230ebc093801500220fb406689ed041a02dc03f83af0af20c9450f4011875e01f44f68a3f0022287c07b82d500fe22b4198842512e503de0088a1f00fe15e44b980f7016101f62e1806300fe289c51f807d12e605d42ee8f29147202dc17b80a680ef1cc42df8076826b0b6c2a9413187d204d208fc83d0d250456768811480ff01fc49240e1823e398c0e2809b05f2038203fc3af00fe049e016895a818b01ec205406380c6031403d80b080c7018c4f68319014e01fc365819281f701540408164818b031409380fb00c7249403189ec824f0314093821513da04c44898063802a018a098c9ed145a2492093c9ed12b60eec00a8a1f024e15ec0cb40c5869e27b409880c513da155c7ee895a818b03144b8413193da05b451d89ed1d020ef44f685791aee2194755885f10c620e443085570a1616cc51f89350b4e04c478f84f31b0628e43ae87270c2a158c2fd843d0e2614543c6416d8af23c2c1d9873881830b54445406b869a287c03583bb018216bc0e9811105d602c40b682cb0a65074e2d781d31dee3aac40b89750161074e2aa8565026b20f42e940c193da018e50f806301620b2c09a806b0742102a035c57912e5018e2b0834d143e13bc16a80c11ade018c1888863076a20e451f806b12e6169c51c85a9103d01ae18c8131143e0d34035856105aa018c2778311076a35bc51f886d0f6a0ecc06085c306ba252c1098be317d603ac1f080b70d620af415d8bf103a61c7c13c86f686bb287c27782d506220ecc1ae40d581aa398a06ec3e91fe9022e06e808a884f0374219441f81ba1422043c0dd010d02d606e80b487c30374283408f81ba023a17cc0dd05f1040e08188e685cf0f8447340838106239a037c06f11cd020604088e685c30b84473426789f2239a07fc0ff11cd03f607e88e684c30b9c47340f181e2239a054c0a911cd02be05788e68443099c110418d831a02420a5c14b045d04d61dd81348407016c101421182ee0842024c1470091032613080c88837086c1b442e98b620ba220cc033086d09de201828480db01b413b404d809a09d2164c0ff0591022e226808a882f1134218440d889a197a202c487140d0ffe2158a0687f311c450343f388e6281a1f0c4f5140d0f1e2318a06866f195450340838106281a17fc429140d0b8e2168a0685b711b450342d988fe281a15cc479140d09a623b8a06847711f4503423988de281a119c47b140d01be0378a06844b15ac5034223888a281a0a9c23102a5085675d88e6816302c447341d187320c141f08d64825704ac59b4141828228120e6c4fb140d06ae0d5812e837704dc0e241ad8906281c0d681bb081a2c7a0ddc45308b22c720d6c483035a281a0c5c483140e102c0dd818b039a115459082691605073611d8cfc8377120c503840b0376073422c822308190736112840a8377114c22b8ae8835b33fc590845519f9068e1348ba0831b2e941348bec831732541348cfe82972e8c1348bea8257355c22b8d4a8227120c1f9410589e2281a065c24f0089028e5cb8ad701be2d1202ac573140d014e5fa8c3f0d92311a022c2390146032c0ce866b034a419c0e285110cda014c02a85ef0be61014058818b0b8216ec2df909907a641340228237078d028e0d280b10bde17cc0ce84050bd6028c0c3818d0256044c28881050b8237ca089c113014606342f785f3033a06940588187016602ac202866b0cda08e417682150a0e2c22089c19d0cda19ac05185bb0036044c1b0412b8be6015402980a319aa17bc0ce81a50162061c05984050cd619b411c82bb06d60d843de85110256239c217830c8147028c0dd819c820b004c28890590b7a37ca051c1a5016602ac2f785f3033a1014336823905d6) (q (ReplayFast.packedGroup 6 0x287c3718ba71a5612745d040898d821b1c5d48c55174d01fe00b8ef5173501ae009800b11b1012e009800b11b2002c00781e3009618245de404b801e002c5d881e300961b8c62a8a1f0d822f0a025c00f0026005c0058bb503c62f041b88a7314e2056c3188d7b093a2eea00bc00b002e2ec40fc8b92802f07b40f38b968027003c0f181be8017003c00581e30ffd003629e800e8017003c31981e3001629ec53c8b97001a2f8c0ff8add20ea012c0098163033a011430680270bea1cb401580170152022c16c8134802f005c1c2830b07360042015c027027a229c04380a88027002c0078b97001a2f8c0ff8add03622fac01082a517e209e400a884b143d00360058323001e18cc0f1828f001a0a8c01082a117ce069c0158329054a07842a780131c3e02841c98774801b003c31981e3033a183400681b306521efc01186e50cb100360078127065e106a005c00f001a01ac03f802320ea002c194832f024d002e0078633001a067430681e300d601fc01180450bea009c025907502c60224005830b002e0ff40544089979a07e45ca407f801e00340ce860d03c6058c31982ad0f7e049c02285f506160ff4057805080d7003c006819d03c618cc3728e4080470c340814021801e09cc063400d801e0a8c035807f018e0034011802120e901fe125806b83c63834063804d87fa02c2011c00f018e0b1420181028043092c0bd837d0c1a031a007c1e30122003c01081850752013408e804b0046067406380270542026c03f80170a2201ac194824b07a601f2035c19d018e00aa011c00f0042013408e81850122078c011816300d607f45378a6d00fb009c02580b1038a366c043815d218e05840ad832903b101ae01081e302c60614007804d023a012c1d48091151e2a345eb8159186e01ac093807f06ee0714008810b06be1462035c32f055e41cc62182ad0c46199c3608b5905a21f82026c1f103ca2e92011c02304f100ae125801106ea0132011c00f058e029a010c1e30aea0084011802b0e2a0abc1528126805700ac0108023001e02440f1806b04ea049c157832f06d602fc53a80fa80d700ac011800f031e078c01882752232045c1048c41188a2ffc03e8bd68057078c2a5817902c50086007802b00d6078c010407d86f21994044402b80d600ac43e4023801e02440f1807d00d600ac701802280fb0ca403e852c8047078c048800f006207042f4802300fa01ae03582090ab101f62f685e905c901ae5df81ef15d5008e007809103c606cc010c3fd014e03f42a186c70d923102007c09103c60c8c5f680210afe2ec40f58b970056008c04c8e0317de09d45e4800f0cca0dcc0ef824280472f8404880210afe2fb45d881eb172e0e2c5f981e30046152c20e8b7f08862fa2011c02117da2ec40f58b9703c609d4191816317920e6c2ba80d2801f0c8c008800f06ee0c9c5f340218122078c010832906d10086191809117c20084008807d06ea0cbc5f3402180d6008404881e30046024c1cb82af0512030638a80a68127225c07a841d04ca102402a812e80470dcc5bf8be1020e078c18c832f1bca0e5c3fe841d0a721e4c5f482810046046a010c06b17da0c8c048818500960084194832f17c2049c03f83750022095401381830282005a010cb7f172e00840258a7914f6078c83990830be22fc40608093062e043431d8161025d024e5cb83730192024c12540c982c62f2470b8e31211903060f1907316fe2e5c0108be1020e01f41b980c105420ab40b18bc902fe2d2a060c39701270ccc063407d97c20c8c0f1801101ee0dd41508be680d702440f1806b030a057409781e3012201ac0c28bed06460ca41978be1024e01fc1ba82a500222fc41cb807d0386052a035c3230a96024c194832f17c22f9c1cb806a81271cec2f487e5112e41cc097826502be1022048c1e3154e03240488bed17c6082c56e80c10aea024a048c1e3154e15d404840c98192068460681f1176903265f680db17c5030655381e30182265c04840c1954e078c060809906462f240648be706ee0a24069cbef03be0eda064c1e30056012c0458bc917da026415682af16962fc406987e117d61fc4408828917e2199c5f686250e2a287c34d8bf5039a1d5402040c183c62a9c04c8274812702445f68be304162b740fa8bb103c6024c0b182a502a1024e0488bed17c6082c56e81e303ea2ec40258aa7005605441919083055e0a940938be702ca2f22048c1e3018204c410381f10d8a03b45da809102a20ac415782a5169e0dec0648bcc81232a9c0f18131040e03b401581f1176a012c5408a8301821b142fc809104da021c045805501c217a42f886370c76304409e81370cc63e7c2338093179a41943f888810d0503860f18131040e2a9c07681f1176a012c0158087011601540f0813d01c2059a098c091018209b45538c0d040a07b45758bbf009604c40f0816d05a6029a0b6c02b04da054415782a5184e049c5eb816586ee0cf419d80a9070a00420a8c0fd009d04c60158637009e03f431b804f00962a345478087011608cc0dd863a8183303c1038c40817f002c09380bf00220f7444b82af0182012c8398639004e085c097815b02c2140a07dc1590aea013a060c163031e061401891190aea1c5408b82091886311462086670111002e09380bf00220f74156907520f2) (ReplayFast.packedGroup 6 0x17443b4049802a00cc20b8569066a186c6ea819f030e14342c985af143e018401c8033082e15a419a861b1baa061c2c985bb143e17b40ce824b047e1ef404e87148073005401c8085009101863b08714809300e40308a1f04fa02c4144809f00d6019c024406b89ce0292033c4bb07c101260308a1f01620a24033806b0092139c7da8d5a80d71b143638d5716ea3ed406f8b3c80cf287c13e80b109ce34147da8ff7164501265bb80df167d00e630f8039066a004c30f87e50072221c19a828904fa287c0308225078e067c0f98035009236bc3b2871480c3187c01c833507f2008c058405d8c920184592832d06f22c5a029c05302210086010901480a70c841bb8375198d013e1e58010809b092c008404b8ba6000c27683e8807f0aa40ce4031801601741704027827606ea010c4ed0255006650f840909da107c095400f86e60312006c01501190006001802117ea0064007803f01ca038c5798b61004e012c62380530062287c13c82890a461bf45ef8bad001a00040ca404b89c20cdc046403f804200640584021804200ae00a91268043008c00a8a1f004202c2011c0a709ce000a010c6ed052604b200cc02117e9003619a8366800730fc00c800d03362a24545802b03c6008c0018c0b007e01f47c4403f8056078c00a840d00260212001c0030faa1fa4015800b003200340cd8ba317aa079c5de829918760a5c3f08b56800700345d18003185a00640cd8312804700ac00581e3002a00345d18003185a009400c819b15d2008c0f48bbd0c6637a471f8c39187a00fc123402b802a00645ea822f00560ecc1bb804300220d7c1f1826e805700ac5f58c2500960a7461d404b801a2e8c0018c2d0032066c43987d517aa0d9414a8bbc80870ecc1bb8399002100ae00a8a1f005630dc35f8c3b001a0064160819d002a02141b79123041e1a4c2d78191024d00ae00680190582067400a860d010a161c66680128007000c00c800d03362e8c6958ae9003a00ac0ce8c390c0a06d401fc7d50fd20064006819b17aa08bc8388df5012a0ddc5ab829b184900ae001861100561b9c5f5800f00660cd419b402b8d421a4c0428c3e80070064006819b174630dc0018beb033a185c0198335208630fc61d86d51e29000e00a8019001a066c1428c39143e30dc35b8c3b000600cc21b803f0d2630fc00c8bd5045e0ecc1bb8011073209ba001c019001a066c5d18bd5045e186c61e829d184a0ddc1d2880d101237343f4824700062252006c019001a00ac0b7860304fd00fe14e8c24805709f40064023986e2ba40898c2c801b2fac010828917d6003c61c800d0452012c053400d80322f54332800d17d6008400781b7001608bc0118ae905660ac46128bbd06ee090c01f87ed04421e3c605886b0fee30da006cbeb00420a2400680a68033019c5f58021001609e461c8275174600ac00c875f0fae1fd402182ab001a0132015c06717d6008413c8275001e002c02180cb04960aac15182a715aa30ec006804f177a30943158a1f0056072409290128087010c033c293187609c40a68c3902021e2461b86b7014d010e5ab800b17d6008c007802104ea09e45d18c39035e1f543eb8df70fea019c5de804320be36dc0e38c3b186e08c4605831f05523092033c22f043208746058c3700960752026c021001600ac16b404b8d8e117a018c0530dfe287a010c067001e008421f81a5018e026c33783df07ae0cdc30b818b004e02d40414021801e008401881a5018e19bc1ef83d70ca60132018c067004201b430c8031066a012c12f840a80972f4c229845517ae12a456d4021845e052c136825f187201b45ea400f801e012c0d280c70cde0f5c007804b0296031c010860d009b185c0c6835308a6068a025c00b01620084026804b07a21a4c28983b8809b002c05880210096144c1dc839f011e3acc1d8404b868a02c2010c021014d00ae0ce800b045e2e8c61c83f70c0a30940d787df11021a0c33182a918750086007804b033a002c01580b30156008400982d5001a092c11e82ab0552030c5ab8c25077e02f413d86b10789012e005802b001e0084009867b04f2005450f82d507a208f41e785a917462f54431883907061294247849110f500ae00782cd004302c40a680c6802f1b1c05340138b5e0fa42e9400f806210d4026400b801e078c0098163071a002c01081e30ae9003620a884b17e21b1c624400b801e004c005819d0a7a012a005c00d001e078c206800d002e012c005800f143e0b4c04080fd03c631541b8806a802f078c2ba80170096009c007860d001a004c0b18a7b14f22f8c0a98beb00fe0b6432c862f0c6200ac3b4815b010d00ae040806f05b218c4015812e80ff003c306804b001a287c0f18013001613b414580f10c5901ae03581ed17861b045de406b91563042025cadd001a287c16981e30026058c058400d83c6002c007800d0ffe012a006c00d001e004c0f181630dc60e32006c00b001a2362009c00b001e078c00981bf0097025c010c02103d207bc5cb4021801604645d840138016003c0f180130042005c02582d900fe01ac5da407f801e012c16c80130042078c03f806b82c2023c058404b8026008400781e300d618240258089081a09a413c82ce8113078c00786090dc634ac167404b83c6003c0358013009618240f28ba30112))) (q (q (ReplayFast.packedGroup 6 0x66028808307e200641c5822b00ea09ac01a4033801e1c74090802f0152216a007c71d0b6200cc007805905d500ce38e80670066001c053808500d608ac010861b1bda3eac006807e810b020c00e808480ff01ac138836d00fd00ce2dd85af0e3a101c28685690a4a1c1c6b580330ba502a60238014814f0dc4052c39f0e39028e058814d04d5005e0d680a3202a05f400b84108067007401980b4814704ac80a40a18eca005204fc5a70081010e02180a680d701ac05340838106029a040c081014d012e02580a68043008405340198032029a03ec07d014d01de03b80a680e701cc053406f80de029a04ec309014d019e03380a681331144053409794a2029a04ac2cb014d024e33e80a68123133c053408d89be029a045c4e3014d017602e80a681131b3c05340878da2029a042c2252141014e09c80cf01a90046029801080871ad402140838d6a107a040c6b5084d006635a801880ff0c14008407d8d6a104a03dc3cd002101de35a865680e71ad41f1406f8d6a2e12036c37300e5019e35a8e2880cb055c00840618e9a004202ec6b50d6501660bd801080930dcc11b4015802a07ca022c37300f500fe00e8c3e807b005436d4037802a333200ec03707f200740e68a1f008a00fc38a8213007a268201fc01d00b2173c01e80ab008a00dc08281cd0b760fe41e383f3047200e4032803f0092084c14f82930602049c01980f300c20174008817b0a320a1c31a874f0a06094c6b2406197a230a46138bb9048a2d4a02ec3730b7609ec1e088931322010c6cd40498072011401f8065003a016401e80ab006e20f40e685bb07f20f1c1f98239033a08d401980cd04960aac00880f300920f0413d8991008601da01fc29d007d00f6022803707f20fcc01c803d00ba00440328493053a0182032c29905bd018624983a304c60a4c1bb806e80bb00f401b804507f20fcc01c824b033a0a6402e403d806e00740e68a1f008a0fe41f9803904ba078c00e8045007a00dc0e68a1f0b760fe41e383f3047200e403080650356039a030c01d008a00dc0e68a1f07f20a5414680610b36167417a8a75067200441bb833e80c3007402c8037039a07cc01c8033003a016401e8037039a16ec1fc83c707e608e40308043015601da030c1e3025e43bc0dc4059806e08e47fa801c808b007430b80390d4209e4142819f008a1a22029c17b071d010e0a3834b0aa500f600d801d803a09e4021803707f2007401e82ab000e103a01ec01d049a00dc1f9803900860fe4029824f046a00f408a82e301620a840d485f71032092c03080a30722012436583a6807b007401b83f307f200e40218053046a0a9401e80150832185c137840e80a701844d0404997ce2b9406f8b52808709c400e403d803a09c401b83f307f200e40218235016200541f08a1f0472018400e824d04960ffc01e8011078e09e402482a701b2035c094827b078201dc4c84049806e0fe401c823907e602c4030801d049e093417f83ff007a00541f08043009216c411a83c7098e0af42cf8058808700dc058801507e600741518085229900f614982a5046a268200ec06d007202c400a803d006e007417f8053053a010a029c50d07c216f425c86ab0d5e1ac42fa826f05ba014c386870906c21e7200ec039016201b4033803d006e0fe41f9807d002a0a6414e83e10d6201fc1378cb3003a35145b68b3309aa323a03fc039050a01f6350819c80cf019c07c86d7033901b601e806101621324210807d0582084c00a807f016e01b404080eb0f5e1ecc41c8867079225444de84fd0b563d6a040c0b1002a0f8403f80d7006e08e401a407f806e0f1c058807d002a0f8426385a10b3e163424a90b500c2084c1fc83f3047201fc15f80810832016602c852105d5016629390e300b21c840a28143028e17d438780d107ca02b2040c037078e02c403e801507c2131c24580610426132421082ff1382073c1e4407f806e01f400a8a1f007a0fe414a807f0c2e021469f8d470d6e351203fc037078e02c403e801507c2131c2cf85a1052a0ce42c682390832049c01a81db061d01f603e8039033a185c06580b1006e0fcc344914c80fb00e4058803704720674350803501ae014600a83e0807b080401c8051007a010e03f819c807b01440218039016200dc1fc83f3002a0a7c14c83e10d6209bc00ecc6f163233745b58ca3003a00f41a840518086014400a8a1f006e0fe41428bd717b21adc5ed4051807200dc1fc80cb033a185c3448cc518de337c8218cdc808701f41d9837700220d7c1b18397007200dc11c804302f60ad42cd874f0102067415d82b722aa00cc028810d021d02061d982b50b3e0e5c03080b1006e0f1c109801507c2131c06c80d7038a0c1c4c8825907cd01f61bb801100860ecc01c807f033a0054137803707e60a7c15a859f02f60e541af8363072e00e428c80ab0166042c03e8bc715e62eb45b084d5093101fe30b82f280fb0a641618617033901be1488af703ee31aa036c0d907c1018600a803707f20fcc01c8085188e1db4579405d9b62080c45a4037806e02c2024c5a102ee0bb201bc015083e00dc30b89aa806f0124381803680930b840244037806e00cc20b40378ad2375401b83350bda012400a8efd143e0484164819f00ba07cc3a681d080bb006c00883150426023c877837115c2) (ReplayFast.packedGroup 5 0x14401c8003003e09f464b8d4b004a0bbc5658ac90582356c24d849f04e2336418987d50fb637dc3f4880f074a0d541c0837f10a61eb4444800500b636e4074400585822cdc80a863f052a022465b81e9000900be00182e1003f000401c801f00460144019401f8162000e1ce8009029a00bc00f8001005e00e401b80ff000500e6045809114a900be0a6839d037a011402c85bb0b5e0fa403185d505d62a4401780b51ad6018400a4037801a05341ce8051187100d670e83aa805b13141d5402b86ae0eaa013c3f50755008e1a283aa801302541d5400180020b9c0828009000e0eac1a28bf4803f001c6874009800204140158009000e008a004c3ab00020b9c00f8009068a04141f8802700aa008402d802c804f0eac000810505ce007c1098345004e00b612b8570804f0eac00082e7005a096a00fc3ab000204141738345003e151450d8aab016e36aa00fc001020a001c015801f00470e74626401f80120fc4010805b0756000408282e7068a095c50d400980020024013801f04ee1e240aa800104760ae4011803507e2169c2ee80b30156084c01e90ef02922adc2694035845a0dc2013c009000208ec173810501b2169c020914c8047014c3e4401f80120004082809e80130004173863f020a002404e88911d2a2a6c50d40098046084c00081050ae20eac2de83f100020b9c11d82b90c7e0d140828aab04ae16a45338867111a025c2cc802710c620e42458d71003e167c2648087004609c413e81d704022eb454c8bdf09aa00245e3829500c9009e1d5834504ae16a405580b312aa096c01381690aa60d2439180988047008c00082e704760414003914c80470eac00082e7068a041405b8aab0ae1005e109808e80030004011801700c6001a00bc023011a005c0034033800e3412004c3ab073a16e40b983810066214405d80b90f9641c472f87ed02660022019c3ab0b7205cc0cc83810ba10086202801d0811006604680830005005e13380028023006c128400f801e183c008822d00e2072a008c00f0c1e019c38e80710f16143c2d881cb006e089c112819d10b2026c00885bb00361cbc45380770d250046003871d001e183c0388037044a16c40e5822710b20044033819d0136086c1188ded0f1602948a682fd0e5d0046007860f00ce1c7403881cb006e089c08f807d0161003e00780a704c21c7400886930022019c007800701460e2c29f8039002d004600780190022001c051853f01610046007871d042a1cbc2d8850d1c6a01c405382670ad2067c02e80a10ece011c008806d05d1006603380c0801f029c00785210312019c38e8033000e006403583d90041)) (q (ReplayFast.packedGroup 4 0x14342b4819f203e3634871800f088e010c0068213011e00b44d0400d801e0014011801b0cee2f8a005c0050b5e02c4025801d0046006c00084230f8a005c5f44007800e0d640024007816200142d78001024604241f7807303020202002c0050162000e000808d073a00240a68002800b00640004003987203fc5f740018002001403180230006001c091807b001602ac01483ad07b6042c1cd400792ca1f1c00240018002002c0018213001a001c00285c300ae2552006c0110009001e0018001050a0014009801d00c6001c011800d006200b40158aed15ae2b9c077800f0f622bc47558283029d002e001813f015602cc1d64001800e00141f48003019602ac00a802100de067405983db003e000c00380cb000a0fa400a802100de067402680b3004a000403c80ab00c6008c2dd803517de2f9c0498049054e0aa4150876301e62ec41b08b7f172e002c5f886f3169500560178015004900be1118025000e000400180cb000a018c01185af0b76013c0b5801f006a2f9c3b1901d0389009606e8004803f01a40024007803e0014012800700c6008c00d8ce700d219da012c007000a018c011801b002a11d400f8be3004e2f9c1f58676803f001400d80690e5d001e001827c800b001c00280010072000c01f40058006007c1428001005e) (ReplayFast.packedGroup 2 0x5003624bc0008007029a0e740de8045000a01ec4b24001800e000c003814d073a06f40048001011a05c43d687b11b823aac01d80270fa60f52003c007000a006c4974007800202c402f8005003616bc2dd80ab0096020400e800b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24417 : (runProg 6 (evenMask 217) (s24417,get4 s24417 0) p24417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4461 u26 26) u62 62) u90 90) u126 126)
  have u81 := (R (R (R (R Z4462 u26 26) u62 62) u90 90) u126 126)
  have u33 := (R (R (R (R Z4463 u26 26) u62 62) u90 90) u126 126)
  have u97 := (R (R (R (R Z4464 u26 26) u62 62) u90 90) u126 126)
  have u38 := (R (R (R (R (R Z5630 u26 26) u62 62) u90 90) u102 102) u126 126)
  have u60 := (R (R (R (R (R Z5650 u26 26) u62 62) u90 90) u124 124) u126 126)
  have good : Claims4 f s24417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,(R (R Z5619 u26 26) u90 90),Z1004,Z1004⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7349 u16 16) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2527 49)⟩,⟨⟨Z185,Z3817,Z185,Z185⟩,⟨(R u70 Z1135 70),(R (R Z6254 u16 16) u80 80),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1885,Z7448,Z1885,Z1885⟩,(R u38 Z2753 38)⟩,⟨⟨Z398,Z4885,Z398,Z398⟩,⟨(R (R Z1275 u17 17) u26 26),Z6786,(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨Z2095,Z7674,Z2095,Z2095⟩,Z2893⟩,⟨⟨(R u109 Z660 109),Z5281,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1475,(R (R Z7177 u16 16) u80 80),Z1475,Z1475⟩,(R u45 Z2308 45),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,(R (R (R (R Z5652 u26 26) u62 62) u90 90) u126 126),Z1027,Z1027⟩,⟨Z1731,(R (R Z7368 u16 16) u80 80),Z1731,Z1731⟩,Z2574⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1185 87),Z6334,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u38 Z1964 38),Z7496,(R u38 Z1964 38),(R u38 Z1964 38)⟩,(R u87 Z2820 87)⟩,⟨⟨(R u78 Z492 78),Z4957,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1383,Z6824,Z1383,Z1383⟩,⟨Z2201,Z7742,Z2201,Z2201⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z5350 u26 26) u62 62) u90 90) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1521,(R (R Z7300 u16 16) u80 80),Z1521,Z1521⟩,(R u109 Z2326 109),Z3353⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1063 u17 17) u23 23),(R (R Z5759 u62 62) u126 126),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨(R u107 Z1815 107),(R (R Z7388 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u60 Z2633 60)⟩,⟨⟨Z328,(R (R Z4749 u62 62) u126 126),Z328,Z328⟩,⟨Z1201,Z6614,Z1201,Z1201⟩,⟨Z2044,Z7573,Z2044,Z2044⟩,Z2850⟩,⟨⟨(R u107 Z554 107),(R (R Z5045 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1408,(R (R Z7037 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u107 Z2228 107),Z7812,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z5410 u62 62) u126 126),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1584,(R (R Z7316 u16 16) u80 80),Z1584,Z1584⟩,(R u109 (R u107 Z2421 107) 109),Z3434⟩⟩,⟨⟨⟨Z160,Z3758,Z160,Z160⟩,⟨Z1099,(R (R Z5966 u16 16) u80 80),Z1099,Z1099⟩,⟨Z1863,Z7408,Z1863,Z1863⟩,(R Z2680 u124 124)⟩,⟨⟨Z360,(R (R Z4832 u26 26) u90 90),Z360,Z360⟩,⟨(R u87 Z1230 87),(R (R Z6769 u16 16) u80 80),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u38 Z2062 38),Z7646,(R u38 Z2062 38),(R u38 Z2062 38)⟩,Z2876⟩,⟨⟨Z611,(R (R Z5240 u26 26) u90 90),Z611,Z611⟩,⟨Z1445,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1445,Z1445⟩,⟨(R u43 Z2249 43),(R Z7847 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3239⟩,⟨⟨(R Z986 u81 81),(R (R (R (R Z5596 u26 26) u62 62) u90 90) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1611,(R (R Z7332 u16 16) u80 80),Z1611,Z1611⟩,(R u49 Z2495 49),Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3598,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1008,(R (R Z5624 u26 26) u90 90),Z1008,Z1008⟩,⟨Z1656,(R (R Z7355 u16 16) u80 80),Z1656,Z1656⟩,(R u49 Z2531 49)⟩,⟨⟨Z189,Z3826,Z189,Z189⟩,⟨(R u70 Z1140 70),(R (R Z6270 u16 16) u80 80),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1889,(R Z7460 u64 64),Z1889,Z1889⟩,(R (R Z2781 u102 102) u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z4896 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1293,Z6794,Z1293,Z1293⟩,⟨(R Z2101 u102 102),Z7679,(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z5305 u62 62) u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1496,(R (R Z7183 u16 16) u80 80),Z1496,Z1496⟩,(R u45 Z2312 45),Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,Z5662,Z1031,Z1031⟩,⟨Z1771,(R (R Z7373 u16 16) u80 80),Z1771,Z1771⟩,(R u49 Z2579 49)⟩,⟨⟨(R u70 Z276 70),Z3868,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u87 Z1189 87),Z6466,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u38 (R Z1969 u6 6) 38),Z7522,(R u38 (R Z1969 u6 6) 38),(R u38 (R Z1969 u6 6) 38)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u78 Z503 78),(R (R Z4982 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1388,Z6841,Z1388,Z1388⟩,⟨Z2205,Z7754,Z2205,Z2205⟩,(R u43 Z3018 43)⟩,⟨⟨Z776,(R (R Z5371 u62 62) u126 126),Z776,Z776⟩,⟨Z1547,(R (R Z7304 u16 16) u80 80),Z1547,Z1547⟩,(R u45 (R u38 Z2331 38) 45),Z3388⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1068 u17 17) u23 23),(R (R Z5805 u62 62) u126 126),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨(R u107 Z1830 107),(R (R Z7392 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2647⟩,⟨⟨(R u87 Z334 87),Z4792,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1215,(R Z6669 u64 64),Z1215,Z1215⟩,⟨Z2049,Z7588,Z2049,Z2049⟩,Z2859⟩,⟨⟨Z559,(R (R Z5195 u26 26) u90 90),Z559,Z559⟩,⟨Z1413,(R (R Z7055 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u107 Z2234 107),Z7819,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R (R (R Z5441 u26 26) u62 62) u90 90) u126 126),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1599,(R (R Z7320 u16 16) u80 80),Z1599,Z1599⟩,(R (R Z2458 u16 16) u64 64),Z3460⟩⟩,⟨⟨⟨Z165,Z3762,Z165,Z165⟩,⟨Z1106,(R (R Z6170 u16 16) u80 80),Z1106,Z1106⟩,⟨Z1869,Z7415,Z1869,Z1869⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z376 u6 6),(R (R Z4837 u26 26) u90 90),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u87 Z1234 87),(R (R Z6773 u16 16) u80 80),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2066,Z7654,Z2066,Z2066⟩,Z2880⟩,⟨⟨(R Z616 u80 80),Z5247,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),Z7102,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u107 Z2269 107),Z3248⟩,⟨⟨Z992,(R (R Z5601 u26 26) u90 90),Z992,Z992⟩,⟨(R u87 Z1615 87),(R (R Z7336 u16 16) u80 80),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2506 113),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R Z5637 u26 26) u90 90),Z1018,Z1018⟩,⟨Z1664,(R (R Z7359 u16 16) u80 80),Z1664,Z1664⟩,(R u113 Z2551 113)⟩,⟨⟨Z193,Z3831,Z193,Z193⟩,⟨(R u87 Z1177 87),(R (R Z6278 u16 16) u80 80),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 (R u38 Z1899 38) 45),Z7468,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨Z459,(R (R Z4924 u26 26) u90 90),Z459,Z459⟩,⟨(R (R Z1302 u81 81) u90 90),Z6801,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7686 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2946⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z5340 u26 26) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1507,Z7283,Z1507,Z1507⟩,(R u109 Z2317 109),Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3652,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,(R (R Z5703 u62 62) u126 126),Z1035,Z1035⟩,⟨(R (R Z1779 u97 97) u102 102),(R (R Z7379 u16 16) u80 80),(R (R Z1779 u97 97) u102 102),(R (R Z1779 u97 97) u102 102)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3882,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1193 87),Z6482,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2017,Z7541,Z2017,Z2017⟩,(R u87 Z2833 87)⟩,⟨⟨(R u43 Z522 43),(R (R Z4990 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1393,Z6858,Z1393,Z1393⟩,⟨(R u43 Z2214 43),Z7784,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z906 u17 17),Z5377,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z7308 u16 16) u80 80),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u109 (R u78 Z2362 78) 109),Z3394⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1076,(R (R Z5841 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1847,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1847,Z1847⟩,Z2666⟩,⟨⟨(R u87 Z342 87),(R (R Z4797 u62 62) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1219,Z6690,Z1219,Z1219⟩,⟨(R u38 Z2053 38),(R Z7604 u64 64),(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z588 u16 16),Z5203,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1421,(R (R Z7059 u16 16) u80 80),Z1421,Z1421⟩,⟨(R u107 Z2240 107),(R Z7829 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u87 Z967 87),(R (R Z5492 u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1603 87),(R (R Z7324 u16 16) u80 80),(R u87 Z1603 87),(R u87 Z1603 87)⟩,Z2482,Z3465⟩⟩,⟨⟨⟨Z175,Z3767,Z175,Z175⟩,⟨(R u70 Z1124 70),(R (R Z6238 u16 16) u80 80),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1875,Z7424,Z1875,Z1875⟩,(R u113 Z2718 113)⟩,⟨⟨(R u70 Z380 70),Z4861,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1240,(R (R Z6777 u16 16) u80 80),Z1240,Z1240⟩,⟨Z2080,(R Z7659 u64 64),Z2080,Z2080⟩,Z2884⟩,⟨⟨(R u45 Z633 45),Z5262,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1465 u90 90) u124 124),Z7161,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u107 Z2275 107),Z3261⟩,⟨⟨Z996,(R (R (R (R Z5606 u26 26) u62 62) u90 90) u126 126),Z996,Z996⟩,⟨Z1621,(R (R Z7340 u16 16) u80 80),Z1621,Z1621⟩,(R u113 Z2512 113),Z3525⟩⟩⟩,⟨⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨Z1023,(R (R Z5642 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z1674 u80 80),(R (R Z7364 u16 16) u80 80),(R Z1674 u80 80),(R Z1674 u80 80)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3854,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1181 87),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z1939 u97 97) u102 102),Z7479,(R (R Z1939 u97 97) u102 102),(R (R Z1939 u97 97) u102 102)⟩,Z2801⟩,⟨⟨(R Z483 u26 26),(R (R Z4939 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1360,(R Z6817 u64 64),Z1360,Z1360⟩,⟨Z2178,Z7723,Z2178,Z2178⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z748 u16 16),(R (R Z5345 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1515,(R (R Z7296 u16 16) u80 80),Z1515,Z1515⟩,(R u109 Z2322 109),Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,(R (R Z5736 u62 62) u126 126),Z1041,Z1041⟩,⟨Z1784,(R (R Z7384 u16 16) u80 80),Z1784,Z1784⟩,(R u113 Z2616 113)⟩,⟨⟨Z302,Z4736,Z302,Z302⟩,⟨(R u87 Z1197 87),Z6578,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2025,Z7557,Z2025,Z2025⟩,Z2843⟩,⟨⟨(R u107 Z545 107),Z5023,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1398,Z6874,Z1398,Z1398⟩,⟨(R u43 Z2224 43),(R Z7807 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u60 Z3067 60)⟩,⟨⟨Z922,(R (R Z5388 u62 62) u126 126),Z922,Z922⟩,⟨Z1576,(R (R Z7312 u16 16) u80 80),Z1576,Z1576⟩,(R u45 (R u43 Z2395 43) 45),Z3417⟩⟩,⟨⟨⟨Z139,Z3735,Z139,Z139⟩,⟨(R Z1093 u81 81),(R (R Z5852 u62 62) u126 126),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1856,Z7402,Z1856,Z1856⟩,(R Z2676 u124 124)⟩,⟨⟨(R u87 Z346 87),(R (R Z4826 u26 26) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1224 u23 23),(R (R Z6765 u16 16) u80 80),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2058,(R Z7622 u64 64),Z2058,Z2058⟩,Z2871⟩,⟨⟨Z593,(R (R Z5235 u26 26) u90 90),Z593,Z593⟩,⟨(R u60 Z1431 60),(R (R Z7063 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2244 43),Z7837,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3234 u64 64)⟩,⟨⟨Z972,(R (R Z5588 u26 26) u90 90),Z972,Z972⟩,⟨(R u87 Z1607 87),(R (R Z7328 u16 16) u80 80),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R Z2486 u80 80),Z3491⟩⟩,⟨⟨⟨Z179,Z3799,Z179,Z179⟩,⟨(R u70 Z1131 70),(R (R Z6246 u16 16) u80 80),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1880,Z7430,Z1880,Z1880⟩,(R u113 Z2726 113)⟩,⟨⟨Z389,Z4871,Z389,Z389⟩,⟨Z1245,Z6781,Z1245,Z1245⟩,⟨Z2084,(R Z7666 u64 64),Z2084,Z2084⟩,Z2888⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5275 u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1471,(R (R Z7173 u16 16) u80 80),Z1471,Z1471⟩,(R u45 Z2300 45),Z3299⟩,⟨⟨Z1000,(R (R Z5612 u26 26) u90 90),Z1000,Z1000⟩,⟨Z1630,(R (R Z7344 u16 16) u80 80),Z1630,Z1630⟩,(R u49 Z2523 49),Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1005,(R (R Z5620 u26 26) u90 90),Z1005,Z1005⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z7350 u16 16) u80 80),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u49 Z2528 49)⟩,⟨⟨Z186,Z3818,Z186,Z186⟩,⟨Z1136,(R (R Z6256 u16 16) u80 80),Z1136,Z1136⟩,⟨Z1886,Z7449,Z1886,Z1886⟩,(R Z2756 u62 62)⟩,⟨⟨(R Z404 u80 80),(R (R Z4887 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1278 u17 17) u26 26),Z6788,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨(R Z2097 u102 102),Z7675,(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 Z663 109),Z5294,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R (R Z7179 u16 16) u80 80),Z1477,Z1477⟩,(R u45 Z2309 45),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,Z5653,Z1028,Z1028⟩,⟨(R u38 Z1742 38),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u38 Z1742 38),(R u38 Z1742 38)⟩,Z2575⟩,⟨⟨(R u65 Z237 65),Z3862,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1186 87),Z6354,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u38 (R Z1965 u6 6) 38),(R Z7500 u64 64),(R u38 (R Z1965 u6 6) 38),(R u38 (R Z1965 u6 6) 38)⟩,Z2821⟩,⟨⟨(R u78 Z496 78),(R (R Z4964 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1384,(R Z6828 u64 64),Z1384,Z1384⟩,⟨Z2202,Z7743,Z2202,Z2202⟩,Z2999⟩,⟨⟨(R Z773 u80 80),(R (R Z5351 u26 26) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R Z7301 u16 16) u80 80),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,(R u109 Z2327 109),Z3357⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1064 u17 17) u23 23),Z5798,(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨(R u107 Z1818 107),(R (R Z7389 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u60 Z2636 60)⟩,⟨⟨(R u87 Z329 87),(R (R Z4771 u26 26) u90 90),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1212,Z6618,Z1212,Z1212⟩,⟨Z2046,Z7574,Z2046,Z2046⟩,Z2852⟩,⟨⟨(R u107 Z556 107),(R (R Z5049 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1409,Z7047,Z1409,Z1409⟩,⟨(R u107 Z2229 107),Z7813,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3105⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z5413 u62 62) u126 126),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1585,(R (R Z7317 u16 16) u80 80),Z1585,Z1585⟩,Z2435,Z3436⟩⟩,⟨⟨⟨Z161,Z3759,Z161,Z161⟩,⟨Z1100,Z5982,Z1100,Z1100⟩,⟨Z1864,Z7411,Z1864,Z1864⟩,(R u49 Z2682 49)⟩,⟨⟨Z363,(R (R Z4833 u26 26) u90 90),Z363,Z363⟩,⟨(R u87 Z1231 87),(R (R Z6770 u16 16) u80 80),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u38 Z2063 38),Z7647,(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z2877⟩,⟨⟨(R Z612 u80 80),(R (R Z5243 u26 26) u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1447,Z7072,Z1447,Z1447⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7850 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3241⟩,⟨⟨Z989,(R (R Z5597 u26 26) u90 90),Z989,Z989⟩,⟨(R u87 Z1612 87),(R (R Z7333 u16 16) u80 80),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2496 49),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3599,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,(R (R Z5632 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1658,(R (R Z7356 u16 16) u80 80),Z1658,Z1658⟩,(R u49 Z2532 49)⟩,⟨⟨Z190,Z3828,Z190,Z190⟩,⟨Z1143,(R (R Z6272 u16 16) u80 80),Z1143,Z1143⟩,⟨Z1890,Z7463,Z1890,Z1890⟩,(R Z2782 u126 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z4899 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1296,Z6796,Z1296,Z1296⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7681 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z5308 u62 62) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1499,(R (R Z7184 u16 16) u80 80),Z1499,Z1499⟩,(R u109 Z2314 109),Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z5671,Z1032,Z1032⟩,⟨Z1772,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1772,Z1772⟩,(R u49 Z2588 49)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3875,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1190 87),Z6470,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2003,Z7526,Z2003,Z2003⟩,(R u87 Z2829 87)⟩,⟨⟨(R Z509 u90 90),(R (R Z4984 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1389,Z6843,Z1389,Z1389⟩,⟨Z2206,Z7755,Z2206,Z2206⟩,(R u107 Z3037 107)⟩,⟨⟨Z883,Z5372,Z883,Z883⟩,⟨(R u78 Z1548 78),(R (R Z7305 u16 16) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u45 (R u38 Z2334 38) 45),Z3390⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1070 87),Z5807,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1833 u97 97),(R (R Z7393 u16 16) u80 80),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u60 Z2648 60)⟩,⟨⟨(R u87 Z336 87),Z4793,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1216,(R Z6671 u64 64),Z1216,Z1216⟩,⟨(R u38 Z2050 38),Z7593,(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R Z2861 u64 64)⟩,⟨⟨Z565,Z5197,Z565,Z565⟩,⟨Z1418,(R (R Z7056 u16 16) u80 80),Z1418,Z1418⟩,⟨(R u107 Z2237 107),(R Z7822 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z5452 u62 62) u126 126),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u87 Z1600 87),(R (R Z7321 u16 16) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R (R Z2459 u16 16) u64 64),Z3462⟩⟩,⟨⟨⟨Z172,Z3763,Z172,Z172⟩,⟨Z1108,(R (R Z6172 u16 16) u80 80),Z1108,Z1108⟩,⟨Z1870,Z7418,Z1870,Z1870⟩,(R u113 Z2712 113)⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4847 u62 62) u126 126),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u87 Z1235 87),(R (R Z6774 u16 16) u80 80),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2067,Z7655,Z2067,Z2067⟩,Z2881⟩,⟨⟨(R Z617 u80 80),Z5248,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z7106 u64 64),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u107 Z2270 107),Z3250⟩,⟨⟨Z993,(R (R Z5602 u26 26) u90 90),Z993,Z993⟩,⟨(R u87 Z1616 87),(R (R Z7337 u16 16) u80 80),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2507 113),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1020,(R (R Z5638 u26 26) u90 90),Z1020,Z1020⟩,⟨Z1666,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1666,Z1666⟩,(R u113 Z2552 113)⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨(R u87 Z1178 87),(R (R Z6280 u16 16) u80 80),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 Z1910 45),Z7469,(R u45 Z1910 45),(R u45 Z1910 45)⟩,(R (R Z2786 u102 102) u126 126)⟩,⟨⟨Z463,Z4926,Z463,Z463⟩,⟨(R (R Z1304 u81 81) u90 90),Z6802,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2155,Z7689,Z2155,Z2155⟩,(R u60 Z2949 60)⟩,⟨⟨Z724,(R (R Z5341 u26 26) u90 90),Z724,Z724⟩,⟨Z1510,(R (R Z7293 u16 16) u80 80),Z1510,Z1510⟩,(R u109 Z2319 109),Z3326⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3653,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1036,(R (R Z5707 u62 62) u126 126),Z1036,Z1036⟩,⟨(R (R Z1780 u97 97) u102 102),(R (R Z7381 u16 16) u80 80),(R (R Z1780 u97 97) u102 102),(R (R Z1780 u97 97) u102 102)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3883,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1194 87),Z6537,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2018,(R Z7545 u64 64),Z2018,Z2018⟩,Z2834⟩,⟨⟨(R u43 Z525 43),(R (R Z5000 u62 62) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1394,(R Z6862 u64 64),Z1394,Z1394⟩,⟨(R u43 Z2218 43),(R Z7786 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R Z5380 u62 62) u126 126),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨Z1572,(R (R Z7309 u16 16) u80 80),Z1572,Z1572⟩,(R u45 (R u43 Z2383 43) 45),Z3395⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1077,Z5843,Z1077,Z1077⟩,⟨Z1849,Z7398,Z1849,Z1849⟩,Z2667⟩,⟨⟨(R u87 Z343 87),(R (R Z4800 u26 26) u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1220,(R (R Z6732 u16 16) u80 80),Z1220,Z1220⟩,⟨Z2054,Z7608,Z2054,Z2054⟩,Z2867⟩,⟨⟨Z589,Z5204,Z589,Z589⟩,⟨(R u60 Z1422 60),(R (R Z7060 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2241 107),Z7833,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u87 Z968 87),(R (R Z5497 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1604,(R (R Z7325 u16 16) u80 80),Z1604,Z1604⟩,(R Z2483 u80 80),Z3467⟩⟩,⟨⟨⟨Z176,Z3773,Z176,Z176⟩,⟨Z1126,(R (R Z6240 u16 16) u80 80),Z1126,Z1126⟩,⟨Z1876,Z7425,Z1876,Z1876⟩,(R u113 Z2719 113)⟩,⟨⟨(R u70 Z382 70),(R (R Z4866 u62 62) u126 126),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1241,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1241,Z1241⟩,⟨Z2081,Z7662,Z2081,Z2081⟩,Z2885⟩,⟨⟨(R u45 Z634 45),(R (R Z5266 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1466,Z7163,Z1466,Z1466⟩,(R u107 Z2277 107),Z3262⟩,⟨⟨Z997,(R (R Z5607 u26 26) u90 90),Z997,Z997⟩,⟨Z1625,(R (R Z7341 u16 16) u80 80),Z1625,Z1625⟩,(R u113 Z2515 113),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1024,(R (R (R (R Z5645 u26 26) u62 62) u90 90) u126 126),Z1024,Z1024⟩,⟨(R Z1675 u80 80),(R (R Z7365 u16 16) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3858,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1182 87),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u38 Z1949 38),Z7480,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R Z2809 u23 23)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4942,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1361,Z6819,Z1361,Z1361⟩,⟨Z2196,Z7733,Z2196,Z2196⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z749 u16 16),(R (R Z5346 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1516,(R (R Z7297 u16 16) u80 80),Z1516,Z1516⟩,(R u109 Z2323 109),Z3339⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨Z1042,(R (R Z5741 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u43 Z1789 43),(R (R Z7385 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2617 113)⟩,⟨⟨Z305,(R (R Z4738 u26 26) u90 90),Z305,Z305⟩,⟨(R u87 Z1198 87),Z6586,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2032,Z7558,Z2032,Z2032⟩,Z2844⟩,⟨⟨(R u107 Z547 107),(R (R Z5027 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1400,Z6875,Z1400,Z1400⟩,⟨(R u43 Z2225 43),Z7808,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z5401 u62 62) u126 126),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1578,(R (R Z7313 u16 16) u80 80),Z1578,Z1578⟩,(R u109 (R u107 Z2409 107) 109),Z3418⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,⟨Z1095,(R (R Z5858 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1858,Z7403,Z1858,Z1858⟩,Z2677⟩,⟨⟨Z348,(R (R Z4827 u26 26) u90 90),Z348,Z348⟩,⟨(R Z1225 u23 23),(R (R Z6766 u16 16) u80 80),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2059,Z7624,Z2059,Z2059⟩,Z2873⟩,⟨⟨Z599,(R (R Z5236 u26 26) u90 90),Z599,Z599⟩,⟨(R u60 Z1432 60),(R (R Z7064 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7839 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u87 Z979 87),(R (R Z5592 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1608,(R (R Z7329 u16 16) u80 80),Z1608,Z1608⟩,(R u49 Z2490 49),Z3493⟩⟩,⟨⟨⟨Z181,Z3800,Z181,Z181⟩,⟨Z1132,(R (R Z6248 u16 16) u80 80),Z1132,Z1132⟩,⟨Z1881,(R Z7433 u64 64),Z1881,Z1881⟩,Z2734⟩,⟨⟨(R u70 Z391 70),Z4872,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1247,Z6783,Z1247,Z1247⟩,⟨Z2092,Z7667,Z2092,Z2092⟩,Z2889⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5276,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1472,(R (R Z7174 u16 16) u80 80),Z1472,Z1472⟩,(R u45 Z2301 45),Z3300⟩,⟨⟨Z1001,(R (R (R (R Z5615 u26 26) u62 62) u90 90) u126 126),Z1001,Z1001⟩,⟨Z1636,(R (R Z7345 u16 16) u80 80),Z1636,Z1636⟩,(R u49 Z2524 49),Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1006,(R (R Z5621 u26 26) u90 90),Z1006,Z1006⟩,⟨Z1652,(R (R Z7353 u16 16) u80 80),Z1652,Z1652⟩,(R u49 Z2529 49)⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨(R u70 Z1137 70),(R (R Z6258 u16 16) u80 80),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1887,Z7456,Z1887,Z1887⟩,Z2764⟩,⟨⟨Z406,(R (R Z4892 u62 62) u126 126),Z406,Z406⟩,⟨(R (R Z1279 u17 17) u26 26),Z6790,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨(R Z2098 u102 102),(R Z7677 u64 64),(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z664 109),(R (R Z5296 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1491,(R (R Z7181 u16 16) u80 80),Z1491,Z1491⟩,(R u45 Z2310 45),(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,Z5657,Z1029,Z1029⟩,⟨(R u38 Z1749 38),(R (R Z7371 u16 16) u80 80),(R u38 Z1749 38),(R u38 Z1749 38)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z239 65),Z3863,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1187 87),Z6386,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u38 (R Z1966 u6 6) 38),Z7502,(R u38 (R Z1966 u6 6) 38),(R u38 (R Z1966 u6 6) 38)⟩,(R u87 Z2822 87)⟩,⟨⟨(R u78 Z498 78),(R (R Z4980 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1385,Z6834,Z1385,Z1385⟩,⟨Z2203,Z7744,Z2203,Z2203⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R Z774 u80 80),Z5353,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R Z7302 u16 16) u80 80),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,(R u109 Z2328 109),Z3359⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z5800 u62 62) u126 126),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨(R u107 Z1819 107),(R (R Z7390 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u60 Z2645 60)⟩,⟨⟨Z331,Z4779,Z331,Z331⟩,⟨Z1213,(R Z6649 u64 64),Z1213,Z1213⟩,⟨Z2047,(R Z7577 u64 64),Z2047,Z2047⟩,Z2853⟩,⟨⟨(R u107 Z557 107),(R (R Z5052 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1411,(R (R Z7053 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R Z7814 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z936,(R (R Z5417 u62 62) u126 126),Z936,Z936⟩,⟨Z1588,(R (R Z7318 u16 16) u80 80),Z1588,Z1588⟩,(R Z2456 u64 64),Z3437⟩⟩,⟨⟨⟨Z162,Z3760,Z162,Z162⟩,⟨Z1102,Z5984,Z1102,Z1102⟩,⟨Z1866,Z7413,Z1866,Z1866⟩,(R u49 Z2688 49)⟩,⟨⟨Z372,(R (R Z4834 u26 26) u90 90),Z372,Z372⟩,⟨(R u87 Z1232 87),(R (R Z6771 u16 16) u80 80),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u38 Z2064 38),Z7648,(R u38 Z2064 38),(R u38 Z2064 38)⟩,Z2878⟩,⟨⟨(R Z613 u80 80),(R (R (R (R Z5245 u26 26) u62 62) u90 90) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,Z7077,Z1456,Z1456⟩,(R u43 Z2251 43),Z3242⟩,⟨⟨Z990,(R (R Z5598 u26 26) u90 90),Z990,Z990⟩,⟨(R u87 Z1613 87),(R (R Z7334 u16 16) u80 80),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2499 49),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3601,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1016,(R (R Z5633 u26 26) u90 90),Z1016,Z1016⟩,⟨Z1660,(R (R Z7357 u16 16) u80 80),Z1660,Z1660⟩,(R u113 Z2549 113)⟩,⟨⟨Z191,Z3829,Z191,Z191⟩,⟨(R u87 Z1175 87),(R (R Z6274 u16 16) u80 80),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7464,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R Z2783 u102 102)⟩,⟨⟨(R u65 Z446 65),(R (R Z4903 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1299,Z6797,Z1299,Z1299⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7682,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z5312 u62 62) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1500,(R (R Z7185 u16 16) u80 80),Z1500,Z1500⟩,(R u109 Z2315 109),Z3321⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1033,(R (R Z5678 u62 62) u126 126),Z1033,Z1033⟩,⟨Z1773,(R (R Z7377 u16 16) u80 80),Z1773,Z1773⟩,(R u113 Z2602 113)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3880,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1191 87),Z6474,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2006,Z7527,Z2006,Z2006⟩,(R u87 Z2831 87)⟩,⟨⟨Z512,(R (R Z4985 u26 26) u90 90),Z512,Z512⟩,⟨Z1390,Z6844,Z1390,Z1390⟩,⟨(R u43 Z2212 43),Z7759,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z904 u17 17) u26 26),Z5375,(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨(R u78 Z1553 78),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u109 Z2356 109),Z3392⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1071 87),(R (R Z5812 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1837,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1837,Z1837⟩,Z2651⟩,⟨⟨(R u87 Z340 87),Z4794,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1217,Z6674,Z1217,Z1217⟩,⟨(R u38 Z2051 38),Z7600,(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R Z2864 u64 64)⟩,⟨⟨Z579,Z5198,Z579,Z579⟩,⟨Z1419,(R (R Z7057 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u107 Z2238 107),Z7823,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z960 u17 17),(R (R Z5462 u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1601,(R (R Z7322 u16 16) u80 80),Z1601,Z1601⟩,(R (R Z2460 u16 16) u64 64),Z3463⟩⟩,⟨⟨⟨Z173,Z3764,Z173,Z173⟩,⟨Z1110,(R (R Z6234 u16 16) u80 80),Z1110,Z1110⟩,⟨Z1873,Z7419,Z1873,Z1873⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z378 u16 16),(R (R Z4857 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1236 87),(R (R Z6775 u16 16) u80 80),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2068,Z7656,Z2068,Z2068⟩,Z2882⟩,⟨⟨Z618,Z5257,Z618,Z618⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z7151 u64 64),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u107 Z2272 107),Z3258⟩,⟨⟨Z994,(R (R Z5603 u26 26) u90 90),Z994,Z994⟩,⟨Z1617,(R (R Z7338 u16 16) u80 80),Z1617,Z1617⟩,(R u113 Z2508 113),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1021,(R (R Z5639 u26 26) u90 90),Z1021,Z1021⟩,⟨Z1669,(R (R Z7362 u16 16) u80 80),Z1669,Z1669⟩,(R u113 Z2553 113)⟩,⟨⟨(R u1 Z206 1),Z3848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1179 87),(R (R Z6286 u16 16) u80 80),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1930 109),Z7474,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787⟩,⟨⟨Z474,Z4928,Z474,Z474⟩,⟨(R (R Z1305 u81 81) u90 90),Z6803,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2175,(R Z7711 u64 64),Z2175,Z2175⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z746 u16 16),(R (R Z5342 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1513,(R (R Z7294 u16 16) u80 80),Z1513,Z1513⟩,(R u109 Z2320 109),Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,Z5716,Z1038,Z1038⟩,⟨(R Z1781 u97 97),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2612 113)⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3884,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1195 87),Z6550,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2020,Z7552,Z2020,Z2020⟩,Z2840⟩,⟨⟨(R u43 Z531 43),(R (R Z5010 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1395,Z6869,Z1395,Z1395⟩,⟨(R u43 Z2222 43),(R Z7790 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R Z908 u17 17) u26 26),Z5381,(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨Z1573,(R (R Z7310 u16 16) u80 80),Z1573,Z1573⟩,(R u45 (R u43 Z2393 43) 45),Z3399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1082 87),(R (R Z5845 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1850,Z7399,Z1850,Z1850⟩,Z2673⟩,⟨⟨Z344,Z4804,Z344,Z344⟩,⟨Z1221,(R (R Z6748 u16 16) u80 80),Z1221,Z1221⟩,⟨Z2056,(R Z7611 u64 64),Z2056,Z2056⟩,Z2868⟩,⟨⟨(R Z590 u16 16),(R (R Z5206 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1423 60),(R (R Z7061 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2242,Z7834,Z2242,Z2242⟩,Z3211⟩,⟨⟨(R u87 Z969 87),(R (R Z5508 u62 62) u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1605,(R (R Z7326 u16 16) u80 80),Z1605,Z1605⟩,(R Z2484 u80 80),Z3488⟩⟩,⟨⟨⟨Z177,Z3793,Z177,Z177⟩,⟨(R u70 Z1127 70),(R (R Z6242 u16 16) u80 80),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1877,Z7426,Z1877,Z1877⟩,(R u113 Z2720 113)⟩,⟨⟨(R u70 Z383 70),Z4869,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1242,Z6779,Z1242,Z1242⟩,⟨Z2082,Z7663,Z2082,Z2082⟩,Z2886⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5267,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1467,(R Z7166 u64 64),Z1467,Z1467⟩,(R u45 Z2298 45),Z3263⟩,⟨⟨Z998,(R (R Z5608 u26 26) u90 90),Z998,Z998⟩,⟨Z1626,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1626,Z1626⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,(R (R Z5646 u26 26) u90 90),Z1025,Z1025⟩,⟨(R Z1676 u80 80),(R (R Z7366 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3859,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1183 87),Z6302,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u38 Z1955 38),(R Z7482 u64 64),(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R Z2810 u23 23)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4946,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1362,Z6822,Z1362,Z1362⟩,⟨Z2197,Z7736,Z2197,Z2197⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨Z750,(R (R Z5347 u26 26) u90 90),Z750,Z750⟩,⟨Z1517,(R (R Z7298 u16 16) u80 80),Z1517,Z1517⟩,(R u109 Z2324 109),Z3351⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1050,(R (R Z5748 u62 62) u126 126),Z1050,Z1050⟩,⟨(R u43 Z1801 43),(R (R Z7386 u16 16) u80 80),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2626⟩,⟨⟨Z309,Z4744,Z309,Z309⟩,⟨(R u87 Z1199 87),Z6606,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2038,Z7569,Z2038,Z2038⟩,Z2846⟩,⟨⟨(R u107 Z548 107),(R (R Z5040 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1401,(R Z6877 u64 64),Z1401,Z1401⟩,⟨(R u107 Z2226 107),Z7809,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z5403,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1579,(R (R Z7314 u16 16) u80 80),Z1579,Z1579⟩,(R u109 (R u107 Z2419 107) 109),Z3420⟩⟩,⟨⟨⟨Z158,Z3739,Z158,Z158⟩,⟨Z1096,(R (R Z5862 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1859,Z7405,Z1859,Z1859⟩,(R Z2678 u124 124)⟩,⟨⟨Z353,(R (R Z4829 u26 26) u90 90),Z353,Z353⟩,⟨(R u87 Z1228 87),(R (R Z6767 u16 16) u80 80),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u38 Z2060 38),(R Z7626 u64 64),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2874⟩,⟨⟨Z605,(R (R Z5237 u26 26) u90 90),Z605,Z605⟩,⟨(R u60 Z1433 60),(R (R Z7065 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2247 43),Z7843,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3237⟩,⟨⟨(R u87 Z980 87),(R (R Z5593 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1609 87),(R (R Z7330 u16 16) u80 80),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u49 Z2491 49),Z3495⟩⟩,⟨⟨⟨Z182,Z3810,Z182,Z182⟩,⟨(R u70 Z1133 70),(R (R Z6250 u16 16) u80 80),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1882,Z7444,Z1882,Z1882⟩,(R u38 Z2746 38)⟩,⟨⟨(R u70 Z392 70),(R (R Z4874 u62 62) u126 126),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1253,Z6784,Z1253,Z1253⟩,⟨Z2093,Z7668,Z2093,Z2093⟩,Z2891⟩,⟨⟨(R u109 Z657 109),Z5278,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1473,(R (R Z7175 u16 16) u80 80),Z1473,Z1473⟩,(R u45 Z2306 45),Z3310⟩,⟨⟨Z1002,(R (R Z5616 u26 26) u90 90),Z1002,Z1002⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7347 u16 16) u80 80),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2525 49),Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1007,(R (R (R (R Z5623 u26 26) u62 62) u90 90) u126 126),Z1007,Z1007⟩,⟨Z1655,(R (R Z7354 u16 16) u80 80),Z1655,Z1655⟩,(R u49 Z2530 49)⟩,⟨⟨Z188,Z3825,Z188,Z188⟩,⟨(R u70 Z1138 70),(R (R Z6266 u16 16) u80 80),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1888,Z7457,Z1888,Z1888⟩,Z2773⟩,⟨⟨(R u1 Z414 1),Z4894,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1292,Z6793,Z1292,Z1292⟩,⟨(R Z2099 u102 102),Z7678,(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z5301 u62 62) u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1493,(R (R Z7182 u16 16) u80 80),Z1493,Z1493⟩,(R u45 Z2311 45),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3637,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1030,(R (R Z5661 u62 62) u126 126),Z1030,Z1030⟩,⟨(R Z1755 u33 33),(R (R Z7372 u16 16) u80 80),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3866,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1188 87),Z6434,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u38 (R Z1967 u6 6) 38),Z7507,(R u38 (R Z1967 u6 6) 38),(R u38 (R Z1967 u6 6) 38)⟩,(R u87 Z2823 87)⟩,⟨⟨Z500,(R (R Z4981 u26 26) u90 90),Z500,Z500⟩,⟨Z1387,Z6839,Z1387,Z1387⟩,⟨Z2204,Z7749,Z2204,Z2204⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R Z775 u80 80),Z5363,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R Z7303 u16 16) u80 80),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,(R u45 Z2330 45),Z3384⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1067 u17 17),Z5801,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R u107 Z1828 107),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u60 Z2646 60)⟩,⟨⟨(R u87 Z332 87),(R (R Z4782 u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1214,Z6658,Z1214,Z1214⟩,⟨Z2048,(R Z7587 u64 64),Z2048,Z2048⟩,Z2856⟩,⟨⟨(R u107 Z558 107),(R (R Z5056 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,(R (R Z7054 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R Z7816 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z5433 u26 26) u90 90),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1591,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1591,Z1591⟩,(R Z2457 u16 16),Z3439⟩⟩,⟨⟨⟨Z164,Z3761,Z164,Z164⟩,⟨Z1104,Z6154,Z1104,Z1104⟩,⟨Z1867,Z7414,Z1867,Z1867⟩,(R u49 Z2694 49)⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (R (R (R Z4836 u26 26) u62 62) u90 90) u126 126),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R u87 Z1233 87),(R (R Z6772 u16 16) u80 80),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u38 Z2065 38),(R Z7651 u64 64),(R u38 Z2065 38),(R u38 Z2065 38)⟩,Z2879⟩,⟨⟨(R Z614 u80 80),(R (R Z5246 u26 26) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1460 u90 90),Z7090,(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u60 (R u43 Z2252 43) 60),Z3246⟩,⟨⟨Z991,(R (R Z5599 u26 26) u90 90),Z991,Z991⟩,⟨Z1614,(R (R Z7335 u16 16) u80 80),Z1614,Z1614⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,(R (R (R (R Z5636 u26 26) u62 62) u90 90) u126 126),Z1017,Z1017⟩,⟨Z1662,(R (R Z7358 u16 16) u80 80),Z1662,Z1662⟩,(R u113 Z2550 113)⟩,⟨⟨Z192,Z3830,Z192,Z192⟩,⟨(R u87 Z1176 87),(R (R Z6276 u16 16) u80 80),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 (R u38 Z1898 38) 45),(R Z7467 u64 64),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,(R (R Z2784 u102 102) u126 126)⟩,⟨⟨Z455,Z4921,Z455,Z455⟩,⟨(R (R Z1301 u81 81) u90 90),Z6798,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7684 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2942⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z5314 u26 26) u90 90),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1506,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1506,Z1506⟩,(R u109 Z2316 109),Z3322⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3649,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,(R (R Z5696 u62 62) u126 126),Z1034,Z1034⟩,⟨(R (R Z1778 u97 97) u102 102),(R (R Z7378 u16 16) u80 80),(R (R Z1778 u97 97) u102 102),(R (R Z1778 u97 97) u102 102)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u70 Z285 70),Z3881,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u87 Z1192 87),Z6478,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2012,Z7534,Z2012,Z2012⟩,(R u87 Z2832 87)⟩,⟨⟨(R u43 Z519 43),(R (R (R (R Z4989 u26 26) u62 62) u90 90) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1391,Z6851,Z1391,Z1391⟩,⟨(R u43 Z2213 43),(R Z7775 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z905 u17 17) u26 26),Z5376,(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨(R u78 Z1559 78),(R (R Z7307 u16 16) u80 80),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u109 (R u78 Z2359 78) 109),Z3393⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1072 87),(R (R Z5816 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1843,(R (R (R Z7396 u16 16) u64 64) u80 80),Z1843,Z1843⟩,Z2661⟩,⟨⟨Z341,Z4795,Z341,Z341⟩,⟨Z1218,Z6678,Z1218,Z1218⟩,⟨(R u38 Z2052 38),Z7601,(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z586 u16 16),Z5199,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1420 60),(R (R Z7058 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2239 107),(R Z7826 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z962 u17 17) u23 23),(R (R Z5479 u62 62) u126 126),(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨Z1602,(R (R Z7323 u16 16) u80 80),Z1602,Z1602⟩,Z2475,Z3464⟩⟩,⟨⟨⟨Z174,Z3765,Z174,Z174⟩,⟨Z1113,(R (R Z6236 u16 16) u80 80),Z1113,Z1113⟩,⟨Z1874,(R Z7422 u64 64),Z1874,Z1874⟩,(R u113 Z2714 113)⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4859,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u87 Z1237 87),(R (R Z6776 u16 16) u80 80),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2069,Z7657,Z2069,Z2069⟩,Z2883⟩,⟨⟨(R u45 Z631 45),Z5258,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1464 u124 124),Z7152,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u107 Z2273 107),Z3260⟩,⟨⟨Z995,(R (R Z5604 u26 26) u90 90),Z995,Z995⟩,⟨(R u87 Z1618 87),(R (R Z7339 u16 16) u80 80),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2511 113),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3616,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1022,(R (R (R (R Z5641 u26 26) u62 62) u90 90) u126 126),Z1022,Z1022⟩,⟨(R Z1672 u80 80),(R (R Z7363 u16 16) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3849,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1180 87),(R (R Z6288 u16 16) u80 80),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1931 109),(R Z7478 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2795⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4935 u62 62) u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1306 u81 81),Z6813,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2177,(R Z7722 u64 64),Z2177,Z2177⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R Z747 u16 16),(R (R Z5343 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1514,(R (R Z7295 u16 16) u80 80),Z1514,Z1514⟩,(R u109 Z2321 109),Z3335⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1040,(R (R Z5723 u62 62) u126 126),Z1040,Z1040⟩,⟨(R (R Z1782 u97 97) u102 102),(R (R Z7383 u16 16) u80 80),(R (R Z1782 u97 97) u102 102),(R (R Z1782 u97 97) u102 102)⟩,(R u113 Z2614 113)⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R u87 Z1196 87),(R Z6566 u64 64),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2021,(R Z7556 u64 64),Z2021,Z2021⟩,Z2841⟩,⟨⟨(R u107 Z542 107),Z5022,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1397,(R Z6873 u64 64),Z1397,Z1397⟩,⟨(R u43 Z2223 43),Z7799,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u60 Z3061 60)⟩,⟨⟨Z921,Z5384,Z921,Z921⟩,⟨Z1575,(R (R Z7311 u16 16) u80 80),Z1575,Z1575⟩,(R u45 (R u43 Z2394 43) 45),Z3412⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1083 87),(R (R Z5848 u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1853,Z7401,Z1853,Z1853⟩,(R Z2675 u124 124)⟩,⟨⟨(R u87 Z345 87),(R (R Z4811 u62 62) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1223 u23 23),(R (R Z6764 u16 16) u80 80),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2057,Z7618,Z2057,Z2057⟩,Z2869⟩,⟨⟨(R Z591 u16 16),Z5207,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,(R (R Z7062 u16 16) u80 80),Z1430,Z1430⟩,⟨(R u43 Z2243 43),(R Z7836 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z970,(R (R Z5587 u26 26) u90 90),Z970,Z970⟩,⟨(R u87 Z1606 87),(R (R Z7327 u16 16) u80 80),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R Z2485 u80 80),Z3489⟩⟩,⟨⟨⟨Z178,Z3794,Z178,Z178⟩,⟨Z1128,(R (R Z6244 u16 16) u80 80),Z1128,Z1128⟩,⟨Z1879,Z7429,Z1879,Z1879⟩,(R u113 Z2725 113)⟩,⟨⟨Z386,Z4870,Z386,Z386⟩,⟨Z1244,Z6780,Z1244,Z1244⟩,⟨Z2083,Z7664,Z2083,Z2083⟩,Z2887⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5273,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1468,(R Z7169 u64 64),Z1468,Z1468⟩,(R u45 Z2299 45),Z3298⟩,⟨⟨Z999,(R (R Z5610 u26 26) u90 90),Z999,Z999⟩,⟨Z1627,(R (R Z7343 u16 16) u80 80),Z1627,Z1627⟩,Z2522,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1026,(R (R (R (R Z5648 u26 26) u62 62) u90 90) u126 126),Z1026,Z1026⟩,⟨(R Z1677 u80 80),(R (R Z7367 u16 16) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1184 87),Z6330,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u38 Z1960 38),(R Z7485 u64 64),(R u38 Z1960 38),(R u38 Z1960 38)⟩,(R u87 Z2817 87)⟩,⟨⟨(R u78 Z486 78),(R (R Z4950 u62 62) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1365,Z6823,Z1365,Z1365⟩,⟨Z2200,Z7737,Z2200,Z2200⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z767,(R (R Z5348 u26 26) u90 90),Z767,Z767⟩,⟨Z1519,(R (R Z7299 u16 16) u80 80),Z1519,Z1519⟩,(R u109 Z2325 109),Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1051,(R (R Z5752 u62 62) u126 126),Z1051,Z1051⟩,⟨(R Z1807 u33 33),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z1807 u33 33),(R Z1807 u33 33)⟩,Z2628⟩,⟨⟨(R Z323 u23 23),Z4745,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1200 87),Z6610,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2043,Z7570,Z2043,Z2043⟩,Z2847⟩,⟨⟨(R u107 Z551 107),Z5042,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1407,(R Z6880 u64 64),Z1407,Z1407⟩,⟨(R u107 Z2227 107),(R Z7811 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z932 u81 81),(R (R Z5406 u62 62) u126 126),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1582,(R (R Z7315 u16 16) u80 80),Z1582,Z1582⟩,(R u109 (R u107 Z2420 107) 109),Z3432⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,⟨Z1097,(R (R Z5871 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1862,Z7406,Z1862,Z1862⟩,(R Z2679 u124 124)⟩,⟨⟨Z359,(R (R Z4831 u26 26) u90 90),Z359,Z359⟩,⟨(R u87 Z1229 87),(R (R Z6768 u16 16) u80 80),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u38 Z2061 38),(R Z7631 u64 64),(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2875⟩,⟨⟨Z607,(R (R Z5238 u26 26) u90 90),Z607,Z607⟩,⟨Z1444,(R (R Z7066 u16 16) u80 80),Z1444,Z1444⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7845 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3238⟩,⟨⟨(R u87 Z981 87),(R (R Z5594 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1610,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1610,Z1610⟩,(R u49 Z2492 49),Z3496⟩⟩,⟨⟨⟨Z184,Z3814,Z184,Z184⟩,⟨Z1134,(R (R Z6252 u16 16) u80 80),Z1134,Z1134⟩,⟨Z1883,Z7447,Z1883,Z1883⟩,(R u38 Z2750 38)⟩,⟨⟨(R u70 Z395 70),Z4884,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1254,Z6785,Z1254,Z1254⟩,⟨Z2094,Z7673,Z2094,Z2094⟩,Z2892⟩,⟨⟨(R u109 Z659 109),Z5280,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1474,(R (R Z7176 u16 16) u80 80),Z1474,Z1474⟩,(R u45 Z2307 45),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z1003,(R (R Z5618 u26 26) u90 90),Z1003,Z1003⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7348 u16 16) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2526 49),Z3561⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24417 ok24417)
