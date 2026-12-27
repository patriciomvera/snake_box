import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23296 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568939716652) (lf 57349) (lf 57349)) (node (lf 1941677) (lf 8264961087021922041886) (lf 1941677) (lf 1941677)) (node (lf 1008921229322158224) (lf 954873079682203720) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 70926621024313)) (node (node (lf 110512261243017) (lf 109962102440008) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737953443865) (lf 954855487496159272) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 1071984262045827155) (lf 761931) (lf 761931)) (lf 17248813248)) (node (node (lf 2080579607) (lf 94567664648236) (lf 2080579607) (lf 2080579607)) (node (lf 140200551833759) (lf 11677859886) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990819) (lf 9445498667844487168036) (lf 1990819) (lf 1990819)) (lf 3408201)) (node (node (lf 1400995) (lf 113259898847256) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 13825441870) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 9445795919713545322558) (lf 62129722466349) (lf 62129722466349)) (lf 3441023))) (node (node (node (lf 1597579) (lf 12215148598) (lf 1597579) (lf 1597579)) (node (lf 16040583343) (lf 7527172388865490616350) (lf 16040583343) (lf 16040583343)) (node (lf 102762089264516544363790356) (lf 1008922872817385556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 114852675792889672658419804)) (node (node (lf 9887797121270128132100) (lf 113262784872526) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1531963) (lf 123156845821996) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 9445588724443871952904) (lf 1663131) (lf 1663131)) (lf 3408153)) (node (node (lf 31337759285257) (lf 1179768) (lf 31337759285257) (lf 31337759285257)) (node (lf 17248559289) (lf 105565330604086) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 8707691956389057855526) (lf 16443613413) (lf 16443613413)) (lf 3539285)) (node (node (lf 88859811120682653817520134) (lf 927825093638864920) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947084) (lf 17046683772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773255855) (lf 8781713156148537688168) (lf 140203773255855) (lf 140203773255855)) (lf 113262785069134))) (node (node (node (lf 11074084997) (lf 1335416) (lf 11074084997) (lf 11074084997)) (node (lf 95669055717520) (lf 954849990743326750) (lf 95669055717520) (lf 95669055717520)) (node (lf 1777875) (lf 116009885581324) (lf 1777875) (lf 1777875)) (lf 141304358887615)) (node (node (lf 113810124955783) (lf 139651063988348) (lf 113810124955783) (lf 113810124955783)) (node (lf 35738356211759) (lf 7527172396562072010796) (lf 35738356211759) (lf 35738356211759)) (node (lf 794719) (lf 1153019369732063244) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 3959676955) (lf 1144024266179592264) (lf 3959676955) (lf 3959676955)) (node (lf 8412670172896167502018) (lf 12483166266) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 9445588743135569625130) (lf 16040911047) (lf 16040911047)) (lf 3211625)) (node (node (lf 57728185999397) (lf 94568603549726) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858267791) (lf 7822284280641524072506) (lf 114912858267791) (lf 114912858267791)) (lf 13577380161132188991568) (lf 954870333587488792))) (node (node (node (lf 40134926082057) (lf 1008913531397734458) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802505339063) (lf 116559507521576) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 950363986388828202) (lf 6510288981) (lf 6510288981)) (lf 70927023743041)) (node (node (lf 3422773267) (lf 86871083188254) (lf 3422773267) (lf 3422773267)) (node (lf 106115691405471) (lf 1008900882853265452) (lf 106115691405471) (lf 106115691405471)) (node (lf 843877) (lf 9002866869972572291086) (lf 843877) (lf 843877)) (lf 3391803)) (node (node (lf 999886538786652302) (lf 711652312329994264) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99135754527527676485877768) (lf 123158724870216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108407095464) (lf 9002893914660080746552) (lf 128108407095464) (lf 128108407095464)) (lf 3449251)) (node (node (lf 90068884478223274941366282) (lf 105563719991326) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 900825486644019264) (lf 62127843418185) (lf 62127843418185)) (lf 16443539668) (lf 107212987924510)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087653934) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 7084387480700872769566) (lf 61026049810471) (lf 61026049810471)) (node (lf 942163) (lf 109959485194312) (lf 942163) (lf 942163)) (lf 113643749955258445950812216)) (node (node (lf 1006739467) (lf 1144024269602144328) (lf 1006739467) (lf 1006739467)) (node (lf 11511056563710617518104) (lf 92367030714408) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 104576584825608356753915930) (lf 1099008059235991647) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3514795)) (node (node (lf 10671562903) (lf 95667176210478) (lf 10671562903) (lf 10671562903)) (node (lf 9371810785588483047582) (lf 6863008546213539004462) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315726437) (lf 8707691955289546227748) (lf 7315726437) (lf 7315726437)) (lf 3391821)) (node (node (lf 10773348921001831055364) (lf 10201530392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980235) (lf 14228062292) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233580) (lf 8781695121958818873412) (lf 130307833233580) (lf 130307833233580)) (lf 107212585435160))) (node (node (node (lf 1089541) (lf 12886237248) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 900806794946347038) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406084) (lf 116556555026516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14020088513050675347548)) (node (node (lf 43432789794823) (lf 116561319755860) (lf 43432789794823) (lf 43432789794823)) (node (lf 12550758555) (lf 139649520484396) (lf 12550758555) (lf 12550758555)) (node (lf 6510321749) (lf 9003074032256896827400) (lf 6510321749) (lf 6510321749)) (lf 3522841)) (node (node (lf 84628054252196339615170568) (lf 900822189719748666) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1663171) (lf 116560447045686) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 9445588740936546369574) (lf 16443547813) (lf 16443547813)) (lf 3359067)) (node (node (lf 100617059360903) (lf 954846691403137048) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854109071898132676) (lf 837769594302578742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696787118) (lf 9445831971600308535400) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 10939924604))) (node (node (node (lf 13221798021) (lf 17046986878) (lf 13221798021) (lf 13221798021)) (node (lf 11289668611578869858322) (lf 86869741010974) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1777815) (lf 140751649374220) (lf 1777815) (lf 1777815)) (lf 9445881521099197104318)) (node (node (lf 7600842263877932630150) (lf 837753103238774808) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 69823350956079) (lf 900814491527741484) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843423) (lf 1153022668266995724) (lf 1843423) (lf 1843423)) (lf 3195179)) (node (node (lf 1532059) (lf 116557897138260) (lf 1532059) (lf 1532059)) (node (lf 8412670172895966150788) (lf 109964048269376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 9003074050948594499626) (lf 66528037642313) (lf 66528037642313)) (lf 3285391)) (node (node (lf 12416524455) (lf 7600833264370896437278) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125297862) (lf 900822188109135930) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577880243) (lf 1144021517937393688))) (node (node (node (lf 9740205152083657170950) (lf 900827140743299136) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 9076653869361651925158) (lf 11275305000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 1062965521945559082) (lf 6510288969) (lf 6510288969)) (lf 70926889590849)) (node (node (lf 1220629) (lf 11275468840) (lf 1220629) (lf 1220629)) (node (lf 140200686117047) (lf 1144008871808729132) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925349) (lf 9445831922122285285390) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 6862963498122637312024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614601) (lf 139651399532616) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846266603) (lf 8781695115361749106744) (lf 16846266603) (lf 16846266603)) (lf 3187075)) (node (node (lf 8633913990596238000266) (lf 116558836432926) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573325) (lf 954868681635692608) (lf 123709085573325) (lf 123709085573325)) (lf 17114783987) (lf 900812289283219496)))) (node (node (node (node (lf 1335429) (lf 927848737299611694) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852366) (lf 837756400163045406) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990867) (lf 112158508515404) (lf 1990867) (lf 1990867)) (lf 8523849851)) (node (node (lf 11476787339) (lf 1008918479804039244) (lf 11476787339) (lf 11476787339)) (node (lf 106115288719513) (lf 783720901215895596) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 9445471630853560107016) (lf 2056413) (lf 2056413)) (lf 3260681)) (node (node (lf 12282159251) (lf 12483428410) (lf 12282159251) (lf 12282159251)) (node (lf 12953575609) (lf 837765196524503086) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 9445588739837034741796) (lf 7315693605) (lf 7315693605)) (lf 3359055)) (node (node (lf 8412490009117514285188) (lf 837753101628162072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388921925) (lf 15033368672) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 9445795923012080205892) (lf 1957999) (lf 1957999)) (lf 107213659177000))) (node (node (node (lf 4630585349) (lf 13825761358) (lf 4630585349) (lf 4630585349)) (node (lf 12953444521) (lf 7822338308443889827870) (lf 12953444521) (lf 12953444521)) (node (lf 729171) (lf 1144037459111116896) (lf 729171) (lf 729171)) (lf 115457138711704186634616894)) (node (node (lf 87420906365063) (lf 123158389522528) (lf 87420906365063) (lf 87420906365063)) (node (lf 1532077) (lf 819749698503360556) (lf 1532077) (lf 1532077)) (node (lf 8389369941) (lf 828752495148040204) (lf 8389369941) (lf 8389369941)) (lf 3473695)) (node (node (lf 119309428007061) (lf 102264246075450) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681115941660810297348) (lf 12214829110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 9445534699940041080874) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 8486285992611741450374) (lf 1008889887468552216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970472097464516) (lf 927841586850152502) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 70926084202605) (lf 9445831974898843418734) (lf 70926084202605) (lf 70926084202605)) (lf 774708756306296856))) (node (node (node (lf 9597689991) (lf 1008913531129298998) (lf 9597689991) (lf 9597689991)) (node (lf 1089971177395601554) (lf 1144001175227432990) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827015) (lf 950352990869733412) (lf 1827015) (lf 1827015)) (lf 70927023841401)) (node (node (lf 9731956873) (lf 83572548370456) (lf 9731956873) (lf 9731956873)) (node (lf 69823216705591) (lf 918828890037256236) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1099008059235991564) (lf 1843297) (lf 1843297)) (lf 3162419)) (node (node (lf 1269909) (lf 9664692336) (lf 1269909) (lf 1269909)) (node (lf 8486430125394151096454) (lf 123158187999296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820840) (lf 8707691962986127622194) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457393)) (node (node (lf 11342749833) (lf 774706005648179230) (lf 11342749833) (lf 11342749833)) (node (lf 1712209) (lf 954865383637680186) (lf 1712209) (lf 1712209)) (lf 13724936103172250681444) (lf 878307491057238046))) (node (node (node (lf 92919001325703) (lf 107215269527616) (lf 92919001325703) (lf 92919001325703)) (node (lf 9076653868811560468630) (lf 837761897184313384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 1153044111562899498) (lf 5973286937) (lf 5973286937)) (lf 70926621089889)) (node (node (lf 117108257235091) (lf 927833891879370792) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911309487) (lf 100067235512366) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925351) (lf 9445561709443177447444) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 6510092313) (lf 774702707113295896) (lf 6510092313) (lf 6510092313)) (node (lf 128107668906181) (lf 13691125836) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 9445795916415010439224) (lf 16040943819) (lf 16040943819)) (lf 3416479)) (node (node (lf 59926403964941) (lf 10604216350) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573265) (lf 9371954901322555981888) (lf 123709085573265) (lf 123709085573265)) (lf 1144050111280365750) (lf 107213659013160)))) (node (node (node (node (lf 1335431) (lf 107214061633582) (lf 1335431) (lf 1335431)) (node (lf 12819226791) (lf 7822284265248361283614) (lf 12819226791) (lf 12819226791)) (node (lf 64327403610133) (lf 9371900865823608832078) (lf 64327403610133) (lf 64327403610133)) (lf 17114816747)) (node (node (lf 909820593553129611) (lf 1144026468625399884) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105565532897448) (lf 109962706092076) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728715) (lf 8707691939896383438856) (lf 1728715) (lf 1728715)) (lf 3244301)) (node (node (lf 1253401) (lf 13825605710) (lf 1253401) (lf 1253401)) (node (lf 17248559295) (lf 954858786567913518) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 9445795905419894161444) (lf 15906709733) (lf 15906709733)) (lf 3391829)) (node (node (lf 30239724216359) (lf 900803496411463704) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 1015920) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 9445777915210640457808) (lf 69826572574767) (lf 69826572574767)) (lf 107214598701110))) (node (node (node (lf 2483200005) (lf 15033720928) (lf 2483200005) (lf 2483200005)) (node (lf 11611218065) (lf 927828392710619166) (lf 11611218065) (lf 11611218065)) (node (lf 974931) (lf 139646433460336) (lf 974931) (lf 974931)) (lf 141304358985975)) (node (node (lf 113811198713999) (lf 13087244400) (lf 113811198713999) (lf 113811198713999)) (node (lf 35738356244535) (lf 8264979109117012951084) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843421) (lf 828755793682972684) (lf 1843421) (lf 1843421)) (lf 3227941)) (node (node (lf 7969822186296669536392) (lf 1144019868133081152) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125908377215173) (lf 112162668904506) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 9002839863767970807850) (lf 16040927463) (lf 16040927463)) (lf 3473761)) (node (node (lf 22542605918217) (lf 7379454321087469649950) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 9371954895824997842998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129722695761) (lf 878301993096364056))) (node (node (node (lf 11208351879) (lf 878307492936286266) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 102265856147496) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 1153044111160246308) (lf 1630359) (lf 1630359)) (lf 70927023808625)) (node (node (lf 114358941237384) (lf 10604380190) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638307647519) (lf 954857686519414828) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013431976714764496) (lf 9445480641351349747726) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178809)) (node (node (lf 4228112407) (lf 86871619387416) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 139650862661696) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542568) (lf 9002866893062316474424) (lf 128108541542568) (lf 128108541542568)) (lf 3252619)) (node (node (lf 15637749897) (lf 6862972508620426952734) (lf 15637749897) (lf 15637749897)) (node (lf 53331750412361) (lf 1144016568390123578) (lf 53331750412361) (lf 53331750412361)) (lf 16443654372) (lf 1008913529518686238))) (node (node (node (lf 110511187370117) (lf 918844288233209928) (lf 110511187370117) (lf 110511187370117)) (node (lf 66524816023607) (lf 7600959370658021179432) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368537) (lf 1062953972912513086) (lf 14564368537) (lf 14564368537)) (lf 141304358772929)) (node (node (lf 117108257235077) (lf 900814493138354220) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551866543) (lf 112161863598126) (lf 140200551866543) (lf 140200551866543)) (node (lf 1990891) (lf 9445480653445977653284) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 352291) (lf 102264782405656) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 116562057658446) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224444023324234301610) (lf 8707908142365311565886) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539325)) (node (node (lf 15906218155) (lf 7379517371482252951582) (lf 15906218155) (lf 15906218155)) (node (lf 123709085524113) (lf 105561438748736) (lf 123709085524113) (lf 123709085524113)) (lf 70926621122665) (lf 837764099630121004))))) (node (node (node (node (node (lf 90117) (lf 107213927448620) (lf 90117) (lf 90117)) (node (lf 15906218149) (lf 819742001116659742) (lf 15906218149) (lf 15906218149)) (node (lf 1008921229187940496) (lf 954873080219074632) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 70926620893241)) (node (node (lf 7379382255801213173892) (lf 109964249923656) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 66524816023593) (lf 1008898683024703528) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 1099005860212703315) (lf 1007709) (lf 1007709)) (lf 3187075)) (node (node (lf 3691192343) (lf 94567664681004) (lf 3691192343) (lf 3691192343)) (node (lf 140200551768223) (lf 11677925422) (lf 140200551768223) (lf 140200551768223)) (node (lf 1597603) (lf 8707664933691781955620) (lf 1597603) (lf 1597603)) (lf 3424585)) (node (node (lf 1466531) (lf 116558433779736) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 139651802185806) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 9445831948510564352062) (lf 68726792233005) (lf 68726792233005)) (lf 3473791))) (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (node (lf 16040452239) (lf 7600959365160463040542) (lf 16040452239) (lf 16040452239)) (node (lf 102762974726248130400632852) (lf 116556286525524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020102025499227619436)) (node (node (lf 1207006484530044932) (lf 113262784905294) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 34638576115755) (lf 11543642156) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 8560226073697495678984) (lf 2056347) (lf 2056347)) (lf 3424537)) (node (node (lf 3825410057) (lf 1179772) (lf 3825410057) (lf 3825410057)) (node (lf 565315) (lf 109963377180726) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 8781478932684030279718) (lf 15906676933) (lf 15906676933)) (lf 3359063)) (node (node (lf 100617059377319) (lf 927825094175735832) (lf 100617059377319) (lf 100617059377319)) (node (lf 130305886871749) (lf 7527109351664846848054) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983758) (lf 9003074085033454960744) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 123158389719136))) (node (node (node (lf 13221568645) (lf 1597560) (lf 13221568645) (lf 13221568645)) (node (lf 105564794618000) (lf 9371900839435329765406) (lf 105564794618000) (lf 105564794618000)) (node (lf 1827033) (lf 116011227922444) (lf 1827033) (lf 1827033)) (lf 140204578889919)) (node (node (lf 113811198828687) (lf 711652313672171544) (lf 113811198828687) (lf 113811198828687)) (node (lf 35738356211743) (lf 7600959372857044434988) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 1044936275599491084) (lf 778319) (lf 778319)) (lf 3211559)) (node (node (lf 1302683) (lf 112159850725452) (lf 1302683) (lf 1302683)) (node (lf 7822338331541218279556) (lf 12483231802) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 9445615764733333897258) (lf 16040911015) (lf 16040911015)) (lf 3309929)) (node (node (lf 57727112224777) (lf 6862963501421172195358) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 864793390553235514) (lf 131405666967695) (lf 131405666967695)) (lf 7852679219) (lf 107212585173016))) (node (node (node (lf 9740061028098481635332) (lf 107214866874426) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105015642841239) (lf 123156577386536) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 950367284923760682) (lf 5973385289) (lf 5973385289)) (lf 70927023611969)) (node (node (lf 10403094675) (lf 86871083253790) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117051) (lf 9371954890327439704108) (lf 140200686117051) (lf 140200686117051)) (node (lf 942183) (lf 8707908115977032499214) (lf 942183) (lf 942183)) (lf 3506491)) (node (node (lf 999903581552459926) (lf 92369177608216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99135754527527676485861384) (lf 13422690376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 9445615772429915291704) (lf 7315742763) (lf 7315742763)) (lf 3473785)) (node (node (lf 6862972516324592599178) (lf 109961766567966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192781) (lf 918839885153534016) (lf 62128917192781) (lf 62128917192781)) (lf 8523817079) (lf 1144021518340046878)))) (node (node (node (node (lf 1106053) (lf 878307492130979886) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 7527109338470707314718) (lf 34637770711055) (lf 34637770711055)) (node (lf 679955) (lf 109959485259848) (lf 679955) (lf 679955)) (lf 113643749955258445145505848)) (node (node (lf 2885787659) (lf 927853686511222860) (lf 2885787659) (lf 2885787659)) (node (lf 11511308765289750265880) (lf 92367299149864) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1827037) (lf 1153051255569743955) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 10268893319) (lf 95667176276014) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 7379517380278345973806) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 9002839860469435924516) (lf 7852597349) (lf 7852597349)) (lf 3440973)) (node (node (lf 10773348923200854310916) (lf 10201563160) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893197963) (lf 14228095060) (lf 13893197963) (lf 13893197963)) (node (lf 130307833036972) (lf 9003056050843736145988) (lf 130307833036972) (lf 130307833036972)) (lf 107212988088350))) (node (node (node (lf 872488965) (lf 13087801408) (lf 872488965) (lf 872488965)) (node (lf 11745468585) (lf 900806795214782494) (lf 11745468585) (lf 11745468585)) (node (lf 8117540287063797563540) (lf 1144030862041350228) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14020102025498824900700)) (node (node (lf 43433863667727) (lf 116561319788628) (lf 43433863667727) (lf 43433863667727)) (node (lf 16845856939) (lf 6863008545114027376684) (lf 16845856939) (lf 16845856939)) (node (lf 6510321741) (lf 9445795890026731372552) (lf 6510321741) (lf 6510321741)) (lf 3359007)) (node (node (lf 84122774184073) (lf 1008908580776837178) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 8560226090190170095654) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 127005875298439) (lf 954846691940007960) (lf 127005875298439) (lf 127005875298439)) (node (lf 990906280989769924) (lf 7600959378354602573878) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1144045712428351662) (lf 9003083094431732973676) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 13087408252))) (node (node (node (lf 1006706695) (lf 17047249022) (lf 1006706695) (lf 1006706695)) (node (lf 11289920815357227327522) (lf 1144001175227334686) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728711) (lf 140752454680588) (lf 1728711) (lf 1728711)) (lf 9445881518900173848766)) (node (node (lf 7600842271574581174410) (lf 900803498022076440) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 69823350956063) (lf 900814491796176940) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 1062953972912341004) (lf 1827023) (lf 1827023)) (lf 3244331)) (node (node (lf 10671579283) (lf 116557897236564) (lf 10671579283) (lf 10671579283)) (node (lf 5302198343) (lf 112163071557696) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642281) (lf 9445795908718429044778) (lf 66528037642281) (lf 66528037642281)) (lf 3375473)) (node (node (lf 11342766217) (lf 7822194193255813709854) (lf 11342766217) (lf 11342766217)) (node (lf 8191291231262545068174) (lf 7822338323837052616762) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846315699) (lf 878297595452440606))) (node (node (node (lf 9740205152083657170948) (lf 918841539252813888) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 9076653869361651925142) (lf 139649252048936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 1071972721200316458) (lf 8120967257) (lf 8120967257)) (lf 70926889525345)) (node (node (lf 1243006692703223812) (lf 837761899331797032) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106115691307167) (lf 94566322470956) (lf 106115691307167) (lf 106115691307167)) (node (lf 1990885) (lf 9445471637450629873684) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 4362330137) (lf 7379472332187444281368) (lf 4362330137) (lf 4362330137)) (node (lf 128106595147913) (lf 113263388508236) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 9003056044246666379320) (lf 15906726091) (lf 15906726091)) (lf 3219847)) (node (node (lf 1417261) (lf 123155906297886) (lf 1417261) (lf 1417261)) (node (lf 114912858316945) (lf 954868682172563520) (lf 114912858316945) (lf 114912858316945)) (lf 17114783975) (lf 900827139132686376)))) (node (node (node (node (lf 1597573) (lf 954870335063883822) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594819598) (lf 9371783745845017919518) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728659) (lf 954876378217087054) (lf 1728659) (lf 1728659)) (lf 8389615675)) (node (node (lf 13624270987) (lf 112163273179212) (lf 13624270987) (lf 13624270987)) (node (lf 101717107875993) (lf 100067101294636) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810587) (lf 9445480638052814864392) (lf 1810587) (lf 1810587)) (lf 3293449)) (node (node (lf 10671546503) (lf 12886081600) (lf 10671546503) (lf 10671546503)) (node (lf 1581247) (lf 864786794020339758) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 8560226089090658467876) (lf 7852564549) (lf 7852564549)) (lf 3457359)) (node (node (lf 1026913085091496068) (lf 864774699392434200) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921869) (lf 15033401440) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929871) (lf 9445831951809099235396) (lf 62129856929871) (lf 62129856929871)) (lf 107214061830190))) (node (node (node (lf 1409392645) (lf 13826023502) (lf 1409392645) (lf 1409392645)) (node (lf 11745435793) (lf 918821192918990878) (lf 11745435793) (lf 11745435793)) (node (lf 729159) (lf 1144037459111149664) (lf 729159) (lf 729159)) (lf 115457138711704186097745982)) (node (node (lf 96216999387271) (lf 123158389555296) (lf 96216999387271) (lf 96216999387271)) (node (lf 1581229) (lf 7379535393577343860780) (lf 1581229) (lf 1581229)) (node (lf 8389369933) (lf 855774093314916364) (lf 8389369933) (lf 8389369933)) (lf 3211553)) (node (node (lf 828746454143238280) (lf 105562780860480) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115943859833552900) (lf 139650191573046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 7010591503803715354666) (lf 7449927719) (lf 7449927719)) (lf 3375457)) (node (node (lf 8486322024707295297670) (lf 83571206127640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472298815684) (lf 954863184077553718) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 70926084202601) (lf 878297595049787416))) (node (node (node (lf 11208302727) (lf 100066497790006) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 94569274638376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023647) (lf 1004407181514620964) (lf 2023647) (lf 2023647)) (lf 70927023841393)) (node (node (lf 114908697059465) (lf 83572548403224) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638576082975) (lf 918828890305691692) (lf 34638576082975) (lf 34638576082975)) (node (lf 106390194929471084095537232) (lf 1153051255569743884) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3359031)) (node (node (lf 1810581) (lf 9664692344) (lf 1810581) (lf 1810581)) (node (lf 1646665) (lf 12885819456) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 9003056040948131495986) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3482023)) (node (node (lf 15637749925) (lf 9371720695450234617886) (lf 15637749925) (lf 15637749925)) (node (lf 44535523156041) (lf 954865383906115642) (lf 44535523156041) (lf 44535523156041)) (lf 13724918087124272316500) (lf 900827138461597726))) (node (node (node (lf 110511187370119) (lf 107215269593152) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515577) (lf 837761897721184296) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 855785089840693304) (lf 8120901657) (lf 8120901657)) (lf 70926621089857)) (node (node (lf 14295408787) (lf 92368641327144) (lf 14295408787) (lf 14295408787)) (node (lf 105015911309471) (lf 102266258800686) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990887) (lf 9003056024455457079316) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 158336117375006) (lf 95667712540696) (lf 158336117375006) (lf 158336117375006)) (node (lf 128106595131529) (lf 13691191372) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 9445804923614265196600) (lf 16040943787) (lf 16040943787)) (lf 3441021)) (node (node (lf 59926403915789) (lf 139648580960286) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556937) (lf 105561170247744) (lf 123709085556937) (lf 123709085556937)) (lf 70926621139061) (lf 783720904101576748)))) (node (node (node (node (lf 1597575) (lf 95668451377198) (lf 1597575) (lf 1597575)) (node (lf 11745419407) (lf 864777997390446622) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045589) (lf 113257751642190) (lf 64327672045589) (lf 64327672045589)) (lf 17114816699)) (node (node (lf 1206988890263601156) (lf 954876383787122766) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105565532897432) (lf 112161729380396) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056403) (lf 9002839845076273135624) (lf 2056403) (lf 2056403)) (lf 3293453)) (node (node (lf 1677910025) (lf 14228258900) (lf 1677910025) (lf 1677910025)) (node (lf 1581241) (lf 9371900848231422787630) (lf 1581241) (lf 1581241)) (node (lf 16443580645) (lf 9445831934216913190948) (lf 16443580645) (lf 16443580645)) (lf 3424597)) (node (node (lf 88858040197222780681601030) (lf 900803496679899160) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458639373) (lf 17046683760) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856700463) (lf 9003074071839315427408) (lf 62129856700463) (lf 62129856700463)) (lf 107215269789760))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (node (lf 12953428113) (lf 927828392979054622) (lf 12953428113) (lf 12953428113)) (node (lf 974919) (lf 139646433460344) (lf 974919) (lf 974919)) (lf 141304358985967)) (node (node (lf 96217938911371) (lf 139651063988336) (lf 96217938911371) (lf 96217938911371)) (node (lf 35738356244527) (lf 837764096207568940) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 855777391849848844) (lf 14832804045) (lf 14832804045)) (lf 3260709)) (node (node (lf 972878684850667656) (lf 109960827371592) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 117111478853765) (lf 113262180548666) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 9445561721537805353002) (lf 16577798375) (lf 16577798375)) (lf 3490145)) (node (node (lf 31338833174537) (lf 756691606333358110) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 1144014369366868022) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 111225898279995991999184976) (lf 878304192119652376))) (node (node (node (lf 13355835527) (lf 900827140340645946) (lf 13355835527) (lf 13355835527)) (node (lf 34638441930791) (lf 109962437656616) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 950352991003951142) (lf 2023575) (lf 2023575)) (lf 70927023808609)) (node (node (lf 1204243) (lf 837756401773658142) (lf 1204243) (lf 1204243)) (node (lf 69823216672815) (lf 954857687056285740) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564942040) (lf 8707691943194918322190) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211577)) (node (node (lf 4228112399) (lf 7084261376612771282968) (lf 4228112399) (lf 4228112399)) (node (lf 57729796874249) (lf 112163608428616) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 9445588750832151019576) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375481)) (node (node (lf 8560118005452542083208) (lf 7379481342685233922078) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62127843434569) (lf 102262903865402) (lf 62127843434569) (lf 62127843434569)) (lf 16443654356) (lf 107212987826206))) (node (node (node (lf 92919001391241) (lf 927851487487967304) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339772715033) (lf 7822320299542938452008) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 1062972120357503038) (lf 15101272265) (lf 15101272265)) (lf 17249059040)) (node (node (lf 14295408773) (lf 918828891647868972) (lf 14295408773) (lf 14295408773)) (node (lf 140200551866527) (lf 113261375242286) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925315) (lf 6567806592340562624548) (lf 1925315) (lf 1925315)) (lf 3260741)) (node (node (lf 417827) (lf 105563317338136) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 123159127523406) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 9003056047545201262654) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 130303739125925) (lf 7527091324072197799966) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322191048) (lf 1144019866925072448) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 70926621122617) (lf 918841537910636588))))) (node (node (node (node (node (lf 155653) (lf 1144008874291871788) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 819742001921966110) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 954873080487510088) (lf 1728595) (lf 1728595)) (lf 113643749955258445950943320)) (node (node (lf 7379454313395251101828) (lf 109964249989192) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 66524816023577) (lf 1008898683561574440) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007691) (lf 1099008059235991635) (lf 1007691) (lf 1007691)) (lf 3252619)) (node (node (lf 3691241495) (lf 1144008873016803372) (lf 3691241495) (lf 3691241495)) (node (lf 7084410014100092207262) (lf 11677958190) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8929278100447367282850) (lf 9445534696641506197540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457353)) (node (node (lf 10773096719422698307588) (lf 123155503644696) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893214411) (lf 123159530176596) (lf 13893214411) (lf 13893214411)) (node (lf 110016382146554406048989228) (lf 8560226106682844512324) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506559))) (node (node (node (lf 1597587) (lf 12483584058) (lf 1597587) (lf 1597587)) (node (lf 131403384971431) (lf 7822320294045380313118) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771093) (lf 116556554960980) (lf 134704738771093) (lf 134704738771093)) (lf 14020102025499227619420)) (node (node (lf 1171471) (lf 1008922877850550356) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957843482) (lf 11543707692) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956932425629850) (lf 8707908112678497615880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473689)) (node (node (lf 5972893705) (lf 17046831230) (lf 5972893705) (lf 5972893705)) (node (lf 1614019) (lf 112162400469046) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 9445561719338782097446) (lf 15906676901) (lf 15906676901)) (lf 3424599)) (node (node (lf 100616656707719) (lf 927825094444171288) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306155323589) (lf 8264979114614571089974) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 9445795942803289505896) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 13087408240))) (node (node (node (lf 11074183301) (lf 1335420) (lf 11074183301) (lf 11074183301)) (node (lf 105564794585232) (lf 9371954882630858309662) (lf 105564794585232) (lf 105564794585232)) (node (lf 1777863) (lf 122608297689100) (lf 1777863) (lf 1777863)) (lf 9445881521099734106334)) (node (node (lf 6420178585566483398790) (lf 10201727000) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 69823350956087) (lf 7822320301741961707564) (lf 69823350956087) (lf 69823350956087)) (node (lf 1040479) (lf 1062950674377408524) (lf 1040479) (lf 1040479)) (lf 3227943)) (node (node (lf 1269907) (lf 113259362254926) (lf 1269907) (lf 1269907)) (node (lf 8412634141899923931268) (lf 12483264570) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 9003056036550084984874) (lf 1908841) (lf 1908841)) (lf 3342697)) (node (node (lf 57728185999369) (lf 7379472335485979164702) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717199) (lf 864793391090106426) (lf 131405532717199) (lf 131405532717199)) (lf 16577896691) (lf 107212585238552))) (node (node (node (lf 9740205152082650513412) (lf 107214866939962) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135802505322675) (lf 11275206696) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901717) (lf 950373881993625642) (lf 8120901717) (lf 8120901717)) (lf 70926889590897)) (node (node (lf 12013707411) (lf 86871083286558) (lf 12013707411) (lf 12013707411)) (node (lf 106115691372719) (lf 94566053969964) (lf 106115691372719) (lf 106115691372719)) (node (lf 106994141370981130044981282) (lf 9003056021156922195982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522875)) (node (node (lf 999903581552459918) (lf 7822176175558769311768) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128106595147973) (lf 13422755912) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 9002947957855609290808) (lf 7449960491) (lf 7449960491)) (lf 3506553)) (node (node (lf 8633913991695816810658) (lf 112160789856286) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192777) (lf 927847083871420480) (lf 62128917192777) (lf 62128917192777)) (lf 8121147447) (lf 13087604776)))) (node (node (node (node (lf 1138821) (lf 900827139535339566) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 8264979101420431556638) (lf 61026049777679) (lf 61026049777679)) (node (lf 1745107) (lf 112158240014412) (lf 1745107) (lf 1745107)) (lf 113643749955257345633878072)) (node (node (lf 2885804043) (lf 954875282128011340) (lf 2885804043) (lf 2885804043)) (node (lf 11511308769138242289688) (lf 92367299215400) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1810643) (lf 1099009165123027054) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 12282175639) (lf 95667176308782) (lf 12282175639) (lf 12282175639)) (node (lf 4362592313) (lf 819750797746552878) (lf 4362592313) (lf 4362592313)) (node (lf 7047258181) (lf 9445561718239270469668) (lf 7047258181) (lf 7047258181)) (lf 3457357)) (node (node (lf 774711505958748292) (lf 139648178307096) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8634004080183119200394) (lf 139652204838996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1067481769849749676) (lf 8781713136357328388164) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 92368640737315))) (node (node (node (lf 1409359877) (lf 13423108168) (lf 1409359877) (lf 1409359877)) (node (lf 12953444525) (lf 9371846796239801221150) (lf 12953444525) (lf 12953444525)) (node (lf 9003002018649834406036) (lf 123153356292192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087)) (node (node (lf 87420906365067) (lf 1144030866671910996) (lf 87420906365067) (lf 87420906365067)) (node (lf 9224227823600260169882) (lf 7379517379178834346028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402717) (lf 1153002877057400844) (lf 8389402717) (lf 8389402717)) (lf 3408159)) (node (node (lf 101715094462613) (lf 102264245977146) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 12214730806) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 9445777892120896274470) (lf 1892455) (lf 1892455)) (lf 3440987)) (node (node (lf 6715398561535624495238) (lf 954846692208443416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062963875027697860) (lf 900819988549009462) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9372022478413690945710) (lf 9445804952201567518828) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 139651064135806))) (node (node (node (lf 2617319431) (lf 878304194132918326) (lf 2617319431) (lf 2617319431)) (node (lf 11289920813158002606098) (lf 86869741076510) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023635) (lf 950352989393338382) (lf 2023635) (lf 2023635)) (lf 9408965512754617893054)) (node (node (lf 7600842271574581174406) (lf 918817896531591192) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34638576148527) (lf 9371846803936382615596) (lf 34638576148527) (lf 34638576148527)) (node (lf 2089183) (lf 1099005860212703244) (lf 2089183) (lf 2089183)) (lf 3359023)) (node (node (lf 10671579275) (lf 1144037460319125600) (lf 10671579275) (lf 10671579275)) (node (lf 13893181639) (lf 113262583201856) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 9445804915917683802154) (lf 62129453998121) (lf 62129453998121)) (lf 3408241)) (node (node (lf 15637749927) (lf 774706004842872862) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125297806) (lf 927843785873408058) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007157) (lf 10940039198))) (node (node (node (lf 84122371432583) (lf 954870336271843392) (lf 84122371432583) (lf 84122371432583)) (node (lf 9076626847213796245654) (lf 7379517376979811090472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 1098994318964588586) (lf 6510288921) (lf 6510288921)) (lf 70926889525313)) (node (node (lf 1243039678253408260) (lf 864783497096069160) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 140200686117039) (lf 1144008871808794668) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876163) (lf 9445498659048394145812) (lf 1876163) (lf 1876163)) (lf 3440961)) (node (node (lf 6509813785) (lf 774702706307989528) (lf 6509813785) (lf 6509813785)) (node (lf 128107132035269) (lf 116561923440716) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 9445777902016500924472) (lf 15906726059) (lf 15906726059)) (lf 3375485)) (node (node (lf 24741897609229) (lf 10604118046) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 1008911877164236864) (lf 123709085573321) (lf 123709085573321)) (lf 17114783927) (lf 107213658914856)))) (node (node (node (node (lf 1138823) (lf 1008913530592428078) (lf 1138823) (lf 1138823)) (node (lf 11745452175) (lf 7379562407478526738462) (lf 11745452175) (lf 11745452175)) (node (lf 1744981) (lf 954876378753957966) (lf 1744981) (lf 1744981)) (lf 8523833403)) (node (node (lf 11476885643) (lf 112163273244748) (lf 11476885643) (lf 11476885643)) (node (lf 106115288604825) (lf 102266124582956) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827019) (lf 9445498652451324379144) (lf 1827019) (lf 1827019)) (lf 3178765)) (node (node (lf 12282224791) (lf 13422952520) (lf 12282224791) (lf 12282224791)) (node (lf 17248559295) (lf 7822347324439237607470) (lf 17248559295) (lf 17248559295)) (node (lf 7852564517) (lf 9003056033251550101540) (lf 7852564517) (lf 7852564517)) (lf 3490127)) (node (node (lf 1026915284114751620) (lf 7822320290746845429784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 139653010145376) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856897103) (lf 8707908152260916215888) (lf 62129856897103) (lf 62129856897103)) (lf 1335440))) (node (node (node (lf 2483134469) (lf 14228414548) (lf 2483134469) (lf 2483134469)) (node (lf 12953444497) (lf 918821193455861790) (lf 12953444497) (lf 12953444497)) (node (lf 974937) (lf 8322482288) (lf 974937) (lf 974937)) (lf 115457138711701987074490430)) (node (node (lf 96217938927759) (lf 1144037463741677664) (lf 96217938927759) (lf 96217938927759)) (node (lf 12886425772) (lf 7527109346167288709164) (lf 12886425772) (lf 12886425772)) (node (lf 15101305045) (lf 1153011673150554124) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 972861642219094152) (lf 105562780926016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747322053) (lf 105565599039546) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 8560118005998136262698) (lf 7986798631) (lf 7986798631)) (lf 3408225)) (node (node (lf 1384489) (lf 83571206193176) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 954863184614424630) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856913489) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 107214598438966) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 774711502937882664) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 1098994318561935396) (lf 1826967) (lf 1826967)) (lf 70927023841377)) (node (node (lf 14026940559) (lf 1143997877900525592) (lf 14026940559) (lf 14026940559)) (node (lf 69823216705583) (lf 927836089292013612) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345441489) (lf 1153055653616320524) (lf 141302345441489) (lf 141302345441489)) (lf 3424567)) (node (node (lf 14765211796) (lf 139647641436280) (lf 14765211796) (lf 14765211796)) (node (lf 57729796874309) (lf 12885884992) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 9445795913116475555890) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506545)) (node (node (lf 12416524425) (lf 95668115193886) (lf 12416524425) (lf 12416524425)) (node (lf 53331750412365) (lf 9371954898024021098554) (lf 53331750412365) (lf 53331750412365)) (lf 13724936101522781798484) (lf 918841536971112478))) (node (node (node (lf 84122371432581) (lf 107215269625920) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737953558569) (lf 7379562412976084877352) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272277) (lf 1044936275599712312) (lf 15101272277) (lf 15101272277)) (lf 70926620958785)) (node (node (lf 10268876933) (lf 11543904300) (lf 10268876933) (lf 10268876933)) (node (lf 140200551866551) (lf 105564793733166) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892547) (lf 9003074038853966594068) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 303139) (lf 783709906368053272) (lf 303139) (lf 303139)) (node (lf 8560262142083443769540) (lf 13691224140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846250155) (lf 9445831945212029468728) (lf 16846250155) (lf 16846250155)) (lf 3473789)) (node (node (lf 11611234469) (lf 6863008537417445982238) (lf 11611234469) (lf 11611234469)) (node (lf 114912724066449) (lf 105561438683200) (lf 114912724066449) (lf 114912724066449)) (lf 66528440393785) (lf 11544059948)))) (node (node (node (node (lf 1204363) (lf 107214061666350) (lf 1204363) (lf 1204363)) (node (lf 16040452263) (lf 864777997927317534) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 113258020077646) (lf 64327135043605) (lf 64327135043605)) (lf 1144052310303654074)) (node (node (lf 9887797121270128132100) (lf 113260637323342) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717040758936) (lf 113261241024556) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728667) (lf 9445561702846107680776) (lf 1728667) (lf 1728667)) (lf 3277077)) (node (node (lf 1677893641) (lf 15033565280) (lf 1677893641) (lf 1677893641)) (node (lf 17248559289) (lf 95665834098734) (lf 17248559289) (lf 17248559289)) (node (lf 15638241477) (lf 7010591501604692099110) (lf 15638241477) (lf 15638241477)) (lf 3473749)) (node (node (lf 88859811120685952419553314) (lf 918817895189413912) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59928551661581) (lf 1015928) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 9445795929609149972560) (lf 69826438094895) (lf 69826438094895)) (lf 109964250185800))) (node (node (node (lf 4630814725) (lf 1335408) (lf 4630814725) (lf 4630814725)) (node (lf 12953395345) (lf 954849989938020382) (lf 12953395345) (lf 12953395345)) (node (lf 974871) (lf 116009886015530) (lf 974871) (lf 974871)) (lf 141304358985919)) (node (node (lf 113810124955787) (lf 13087244408) (lf 113810124955787) (lf 113810124955787)) (node (lf 35738356244511) (lf 837764096744439852) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810645) (lf 1153014971685486604) (lf 1810645) (lf 1810645)) (lf 3309861)) (node (node (lf 972878684850651272) (lf 109960827437128) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 125908377247941) (lf 116560715481146) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 8707718980185845383210) (lf 15638257863) (lf 15638257863)) (lf 3514795)) (node (node (lf 57728185999399) (lf 756691606870229022) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644899552838074382) (lf 100063880609846) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13577380161132323242064) (lf 900827138058944536))) (node (node (node (lf 13356032135) (lf 918841538850160698) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407757334) (lf 112161460944936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 950357389318963242) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 70927023808577)) (node (node (lf 3422724115) (lf 900806796556959774) (lf 3422724115) (lf 3422724115)) (node (lf 69823216672799) (lf 954857687324721196) (lf 69823216672799) (lf 69823216672799)) (node (lf 1153045214564942032) (lf 9002839848374808018958) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277113)) (node (node (lf 86441664369572064459407374) (lf 711652311524687896) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485877828) (lf 113263120072776) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 8560172056890246201400) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408249)) (node (node (lf 32438747504683) (lf 100066161770526) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 7600959383852160712768) (lf 62128917192783) (lf 62128917192783)) (lf 134706416615636) (lf 107212987891742))) (node (node (node (lf 110511187435657) (lf 954873085252239432) (lf 110511187435657) (lf 110511187435657)) (node (lf 66524279136297) (lf 8265042157312772997160) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272217) (lf 1098994320709419076) (lf 15101272217) (lf 15101272217)) (lf 17249059008)) (node (node (lf 954846693886673028) (lf 927836090902626348) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642808479) (lf 116559910174766) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925283) (lf 6789167521225479897124) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769480) (lf 13825343566) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 9445777905315035807806) (lf 68727060930637) (lf 68727060930637)) (lf 3383707)) (node (node (lf 15906218155) (lf 7600878300367170224158) (lf 15906218155) (lf 15906218155)) (node (lf 941365585509941392) (lf 1144019866925105216) (lf 941365585509941392) (lf 941365585509941392)) (lf 66528306077753) (lf 954870334929666092))))) (node (node (node (node (node (lf 155655) (lf 11678277678) (lf 155655) (lf 155655)) (node (lf 25841409253391) (lf 9371765731446508404766) (lf 25841409253391) (lf 25841409253391)) (node (lf 696403) (lf 109959216758856) (lf 696403) (lf 696403)) (lf 113643749955258445950943288)) (node (node (lf 7379454317793297612932) (lf 109964250021960) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 66524279021593) (lf 1008898683830009896) (lf 66524279021593) (lf 66524279021593)) (node (lf 614427) (lf 1099008065611399276) (lf 614427) (lf 614427)) (lf 3293443)) (node (node (lf 10268893331) (lf 11678122030) (lf 10268893331) (lf 10268893331)) (node (lf 9371810785588751548590) (lf 139649654702126) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1876069) (lf 8560118002699601379364) (lf 1876069) (lf 1876069)) (lf 3375437)) (node (node (lf 88255274378863047984037892) (lf 10201464856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 14227996756) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233612) (lf 8707908145663846449220) (lf 130307833233612) (lf 130307833233612)) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 13087752250) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 900806794409476126) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470204565) (lf 1144030862041284692) (lf 134704470204565) (lf 134704470204565)) (lf 14020102025499227553884)) (node (node (lf 43432789794827) (lf 116561319690324) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819325107) (lf 11543740460) (lf 12819325107) (lf 12819325107)) (node (lf 1810525) (lf 9445777875628221857800) (lf 1810525) (lf 1810525)) (lf 3490073)) (node (node (lf 5973155865) (lf 100065222721590) (lf 5973155865) (lf 5973155865)) (node (lf 1630403) (lf 113261912113206) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 9002866883166711824422) (lf 16443547845) (lf 16443547845)) (lf 3490135)) (node (node (lf 127005875314855) (lf 8265096191712208519192) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306960629957) (lf 837769593765707830) (lf 130306960629957) (lf 130306960629957)) (node (lf 1076488969238724782) (lf 9003083092232709718120) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 13087408248))) (node (node (node (lf 13221666949) (lf 1597564) (lf 13221666949) (lf 13221666949)) (node (lf 105564660367504) (lf 86869472575518) (lf 105564660367504) (lf 105564660367504)) (node (lf 2023641) (lf 134154579509260) (lf 2023641) (lf 2023641)) (lf 9445881521099733975230)) (node (node (lf 7600770206283894702214) (lf 819738704729260056) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35738356146207) (lf 900814490990870572) (lf 35738356146207) (lf 35738356146207)) (node (lf 778271) (lf 1098979471933243404) (lf 778271) (lf 778271)) (lf 3162411)) (node (node (lf 1269899) (lf 113259362353230) (lf 1269899) (lf 1269899)) (node (lf 8412670170696942895236) (lf 139650460008506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642341) (lf 9445777894319919530026) (lf 66528037642341) (lf 66528037642341)) (lf 3244397)) (node (node (lf 11342766245) (lf 7527046288075924013086) (lf 11342766245) (lf 11342766245)) (node (lf 131405532684431) (lf 900822187572265018) (lf 131405532684431) (lf 131405532684431)) (lf 16443662515) (lf 107212585271320))) (node (node (node (lf 79791760605869319544422404) (lf 107214866972730) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7010591510958326464662) (lf 11275272232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 1044951123436044330) (lf 5973385241) (lf 5973385241)) (lf 70926889590881)) (node (node (lf 7748434236364146507923) (lf 1144001176435408926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372703) (lf 94566322405420) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 9445795893325266255886) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 999903581552427150) (lf 94568200896536) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 110514274869385) (lf 13422788680) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 8707908139066776682552) (lf 16040960235) (lf 16040960235)) (lf 3539321)) (node (node (lf 8633859947400709554314) (lf 113260301500446) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912858317001) (lf 927847084408291392) (lf 114912858317001) (lf 114912858317001)) (lf 8523800631) (lf 900812289282998307)))) (node (node (node (node (lf 1204357) (lf 918841538044854318) (lf 1204357) (lf 1204357)) (node (lf 61027123585039) (lf 837756399626174494) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728707) (lf 1144026463994773580) (lf 1728707) (lf 1728707)) (lf 2056315)) (node (node (lf 10403045515) (lf 954875284275494988) (lf 10403045515) (lf 10403045515)) (node (lf 106115288719529) (lf 95669054717996) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810635) (lf 8707529810309797806088) (lf 1810635) (lf 1810635)) (lf 3211529)) (node (node (lf 10671546515) (lf 12214992950) (lf 10671546515) (lf 10671546515)) (node (lf 1441222253865320504) (lf 837765196256067630) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047258149) (lf 8707718976887310499876) (lf 7047258149) (lf 7047258149)) (lf 3490125)) (node (node (lf 1026915284316102818) (lf 837753101091291160) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1679437) (lf 15033303136) (lf 1679437) (lf 1679437)) (node (lf 130307430383788) (lf 9003074065242245660740) (lf 130307430383788) (lf 130307430383788)) (lf 92368640958504))) (node (node (node (lf 2483101701) (lf 13423370312) (lf 2483101701) (lf 2483101701)) (node (lf 11745468561) (lf 7600977379558972555294) (lf 11745468561) (lf 11745468561)) (node (lf 9003002017000365523092) (lf 1144037459111051360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 115457138711704186634747998)) (node (node (lf 96216999387275) (lf 123158389456992) (lf 96216999387275) (lf 96216999387275)) (node (lf 1581243) (lf 819749698234925100) (lf 1581243) (lf 1581243)) (node (lf 6241820749) (lf 801730896981164044) (lf 6241820749) (lf 6241820749)) (lf 3440927)) (node (node (lf 101715094446217) (lf 102264246042682) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681079912863791333380) (lf 12214796342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 8707664936990316838954) (lf 7449944167) (lf 7449944167)) (lf 3490139)) (node (node (lf 8486322024707362447522) (lf 9371900836136794882072) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1062970472298815690) (lf 927841586313281590) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129856946281) (lf 9445831973799331790956) (lf 62129856946281) (lf 62129856946281)) (lf 878288798956634136))) (node (node (node (lf 2617368583) (lf 900827140072210486) (lf 2617368583) (lf 2617368583)) (node (lf 837769598262853778) (lf 1144001175227400222) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728663) (lf 950352989795991572) (lf 1728663) (lf 1728663)) (lf 2105473)) (node (node (lf 7600842271574514024582) (lf 83572548304920) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638576148511) (lf 918828889500385324) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826975) (lf 1153049056546455564) (lf 1826975) (lf 1826975)) (lf 3457327)) (node (node (lf 12550660251) (lf 9664659568) (lf 12550660251) (lf 12550660251)) (node (lf 13490512007) (lf 116561118134336) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 9445831937515448074282) (lf 66527500509225) (lf 66527500509225)) (lf 3441009)) (node (node (lf 12416524453) (lf 774706005379743774) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092016033906830) (lf 954865383100809274) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867093) (lf 13087522846))) (node (node (node (lf 110510650499207) (lf 1008913531800387648) (lf 110510650499207) (lf 110510650499207)) (node (lf 9076653869361651826838) (lf 7379535391378320605224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 1153037514493132842) (lf 8120901705) (lf 8120901705)) (lf 70926889394241)) (node (node (lf 10268876947) (lf 900812294115098664) (lf 10268876947) (lf 10268876947)) (node (lf 140200686117023) (lf 1144008871808827436) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876131) (lf 8707691946493453205524) (lf 1876131) (lf 1876131)) (lf 3473729)) (node (node (lf 6510092319) (lf 774702706844860440) (lf 6510092319) (lf 6510092319)) (node (lf 114912455598217) (lf 123158993305676) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846282987) (lf 9003074058645175894072) (lf 16846282987) (lf 16846282987)) (lf 3391869)) (node (node (lf 59926403964965) (lf 10604183582) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858284177) (lf 1008911877701107776) (lf 114912858284177) (lf 114912858284177)) (lf 16577781943) (lf 107213658980392)))) (node (node (node (node (lf 1204359) (lf 107214061568046) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 7527136360068471586846) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610181) (lf 954876379022393422) (lf 64327403610181) (lf 64327403610181)) (lf 17114816755)) (node (node (lf 13624500363) (lf 112163273277516) (lf 13624500363) (lf 13624500363)) (node (lf 864792845495894168) (lf 105564659515436) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826971) (lf 8560117987306438590472) (lf 1826971) (lf 1826971)) (lf 3195149)) (node (node (lf 12282159239) (lf 13691387980) (lf 12282159239) (lf 12282159239)) (node (lf 12953575609) (lf 954858786031042606) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 9445777891021384646692) (lf 6778560549) (lf 6778560549)) (lf 3375445)) (node (node (lf 1368103) (lf 900803495874592792) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 983152) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 8781695128555888640080) (lf 69826572574799) (lf 69826572574799)) (lf 1597584))) (node (node (node (lf 4630618117) (lf 14228676692) (lf 4630618117) (lf 4630618117)) (node (lf 12953428137) (lf 9371864810638310735902) (lf 12953428137) (lf 12953428137)) (node (lf 680007) (lf 139646433427568) (lf 680007) (lf 680007)) (lf 115457101795695841518534718)) (node (node (lf 113810124972175) (lf 13087211632) (lf 113810124972175) (lf 113810124972175)) (node (lf 1564735) (lf 7600896322462261133356) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 801734195516096524) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 972878684850667668) (lf 105562780958784) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 125907840344261) (lf 109963645616186) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 8707691958588081111082) (lf 6912794663) (lf 6912794663)) (lf 3440993)) (node (node (lf 31338833174565) (lf 92369580261406) (lf 31338833174565) (lf 31338833174565)) (node (lf 100948774286038799349235726) (lf 1008906379606097974) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 70926084186217) (lf 13087473688))) (node (node (node (lf 10134610055) (lf 1144021519950659638) (lf 10134610055) (lf 10134610055)) (node (lf 34638441930803) (lf 100066832859176) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 1153037514090479652) (lf 2023623) (lf 2023623)) (lf 70927023841345)) (node (node (lf 14026940553) (lf 756691608480841758) (lf 14026940553) (lf 14026940553)) (node (lf 69823216705567) (lf 927836089560449068) (lf 69823216705567) (lf 69823216705567)) (node (lf 9445746397716005191888) (lf 9445471634152094990350) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522871)) (node (node (lf 1302559) (lf 139647641436284) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 12885917760) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 8707718987882426777656) (lf 128108541542600) (lf 128108541542600)) (lf 3277173)) (node (node (lf 15637881001) (lf 6715398556030482104350) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434573) (lf 102262635364410) (lf 62127843434573) (lf 62127843434573)) (lf 134706416615636) (lf 954870333990141982))) (node (node (node (lf 92919001325701) (lf 1144021520621748288) (lf 92919001325701) (lf 92919001325701)) (node (lf 35737953558553) (lf 864783495485456424) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368585) (lf 1098994319904112696) (lf 14564368585) (lf 14564368585)) (lf 70926084087873)) (node (node (lf 14295441557) (lf 837764098355052588) (lf 14295441557) (lf 14295441557)) (node (lf 105015911243935) (lf 109962840309806) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892515) (lf 9445795896623801139220) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 319523) (lf 100065759117336) (lf 319523) (lf 319523)) (node (lf 7969930299079227113608) (lf 139651667968076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 9002893917958615629886) (lf 15772246187) (lf 15772246187)) (lf 3506557)) (node (node (lf 1417387) (lf 7084369466302363254814) (lf 1417387) (lf 1417387)) (node (lf 123709085556881) (lf 1144019866925006912) (lf 123709085556881) (lf 123709085556881)) (lf 70926621139049) (lf 13087637548)))) (node (node (node (node (lf 1335435) (lf 1144021519413788718) (lf 1335435) (lf 1335435)) (node (lf 12819226767) (lf 864777998195752990) (lf 12819226767) (lf 12819226767)) (node (lf 102762974726248130400632900) (lf 113258020143182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 70926889558125)) (node (node (lf 1207006484530044938) (lf 113262784806990) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 105565532782744) (lf 116559775957036) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056395) (lf 8707718961494147710984) (lf 2056395) (lf 2056395)) (lf 3375385)) (node (node (lf 3825410069) (lf 1179760) (lf 3825410069) (lf 3825410069)) (node (lf 2105537) (lf 102266795671606) (lf 2105537) (lf 2105537)) (node (lf 15638241445) (lf 8560118003799113007142) (lf 15638241445) (lf 15638241445)) (lf 3490133)) (node (node (lf 88859811084653856798556166) (lf 7822347312344609701912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 17046683768) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452463) (lf 9445831958406169002064) (lf 140203773452463) (lf 140203773452463)) (lf 112163273441356))) (node (node (node (lf 10000343173) (lf 1597552) (lf 10000343173) (lf 10000343173)) (node (lf 105564794618024) (lf 954849990474891294) (lf 105564794618024) (lf 105564794618024)) (node (lf 103367511432038938879508502) (lf 950352988990685192) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304358953151)) (node (node (lf 96217938911367) (lf 139651063988344) (lf 96217938911367) (lf 96217938911367)) (node (lf 69823350956091) (lf 9371783753541599313964) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810637) (lf 1062947375842476044) (lf 1810637) (lf 1810637)) (lf 3326245)) (node (node (lf 1269787) (lf 109960827469896) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 123157785346106) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 9002866885365735079978) (lf 15638257831) (lf 15638257831)) (lf 3309923)) (node (node (lf 31338833158153) (lf 756691607138664478) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858300559) (lf 7379562422871689527354) (lf 114912858300559) (lf 114912858300559)) (lf 13577380161132323209296) (lf 918841536568459288))) (node (node (node (lf 1122313) (lf 954870335869190202) (lf 1122313) (lf 1122313)) (node (lf 105015777091763) (lf 113260972589096) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 950360687853895722) (lf 1777753) (lf 1777753)) (lf 70927023743073)) (node (node (lf 3422740499) (lf 927828394321231902) (lf 3422740499) (lf 3422740499)) (node (lf 69823216607263) (lf 1008900882584829996) (lf 69823216607263) (lf 69823216607263)) (node (lf 1153045214564909264) (lf 9445561706144642564110) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3359035)) (node (node (lf 105014032031887) (lf 711652312061558808) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135164195684672269221896) (lf 116561655005256) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108541313192) (lf 8707746009480191049784) (lf 128108541313192) (lf 128108541313192)) (lf 3424633)) (node (node (lf 90068884532267570048622626) (lf 102265185058846) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 53331750395977) (lf 7822320312737077985344) (lf 53331750395977) (lf 53331750395977)) (lf 134706416615636) (lf 89620801880094))) (node (node (node (lf 110512261177481) (lf 1008916280780783688) (lf 110512261177481) (lf 110512261177481)) (node (lf 66524279136281) (lf 927833889731887144) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564270233) (lf 1062977062656868435) (lf 14564270233) (lf 14564270233)) (lf 141304291655872)) (node (node (lf 1237015) (lf 94567664582700) (lf 1237015) (lf 1237015)) (node (lf 140200551833775) (lf 123156980039726) (lf 140200551833775) (lf 140200551833775)) (node (lf 1990851) (lf 7010528450110397169700) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 1368227) (lf 112160387203096) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443753096) (lf 13825409102) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930605) (lf 9003074061943710777406) (lf 68727060930605) (lf 68727060930605)) (lf 3408255)) (node (node (lf 1417381) (lf 7822239229252087496734) (lf 1417381) (lf 1417381)) (node (lf 1008921229322190992) (lf 8265096218100487585864) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 66528305946681) (lf 107213927350316))))))
set_option maxRecDepth 524288 in
private def p23296 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd7275cc0ad0162009a75bc4b707e6136229ec37906ee146c29e85589d5b11ac3338eac9d6b09f42f286089d6709a43124eb1896e3abe1f483a89d5b1dbc3124eab8eba1812754c9b9061d3a9e1f285be9d4b1d843814ea3821201f409a4ea18c161d6c3bdc77d098a1dec3184e218c2a131416885e70c611b8671086e09d3f09f474ec5e50c15382e26783011c15108620384209d37132426d4e998a96153c5634e9786960d8274ac5c11d271d7c343c7610e9d002600487310d0d38362668e0c9d2307146484e8f826604d408682989d1b0ddc745c45902691a9638286a49d07182c2cb8e830ec51c7e39e871e9d13132423e84da9d0f016c06447118efa1c42742c2db1cfd383e2068e0e9d0716fc3a8c7530ea1385617d84cd1c293a062678e149b7f133c6df4e7f83320972367c7530d9d1dbe304826984d21dba73ece290dd539ee73686089cf3116422b826a9cef0e1425242698ee21d72133c26708b609a273ac0f71ce7043423c81369ce3101c2e784229c47133c7114e0d85ea383271bc493091638da737c07d1b9d39b66e5875c9cd737440aa4e6980ea01b40134e678bc63862732c7710dc138be3088e2e8da71df43694e638972133c084847d1b720c5426d45418a821b4a71ace3502653986718875a8e471df4391843e8bd317a42f585048eb310343ac46f38dea1bca72fc7830e271d4c3894e5d8a92369272dc4cf05f636fa72cc46f0a92182a71dc4c505be38ea71cc1431c71395e23483e509a5395605d80269ca3133c7284e5388a6116c728c2e11b7d370e05c8dc29bf310346fc4e4f896e0fdc26c46d58ec21b52351c7610d4539362be8dae9c971dec3be8e498dd20c3a723c4cd05de191c25181629c8b13341778db89c87133430d82fb0c9910b6206842c9c8312fc1f58385075538fe28c858888531034214473b8e7a1cea71ec6130c4938ee2cc86329c73133c1738e37822a058a71ac06d00ea37424ddc113137538ce0a680ad02c11b5e37a86d69c631df43bd42c5898a179c16286309c5f13142f382dd0c6138b62f382c51c3138ae07a80ef004d38a63b8876e8e371c6c31287610ee5389e1b187198e321c063b887009c4b1d8438d4e2385e604546df4e19898a184432b8e190c621dbc710c7710efd387e08481369b8f371c3b74e1d8e761cf43b24e1b821a17b41354e198cae385e30886249c2b04246df458f8992163a709c14d02c5061e01e81869c2311dc25e842a9c1f12ec19a842a9c1b186c705c5ed0c8d382628585f90aa11a9e3b2873d0d4d381e28c85589c0b07ac2c44e038a4216220efc175054607bc0ef4e0189e617626ffc4eb09f216226fec31f05691a160c186848ba317ec2e84dfb843614fc0e686c4849f0394103c183049d0236046820703c137e625a842c86cb0d942ab4df7812237da37ec7310df937de10a81e68d371cc434d809a9ba717bc35a418b82ea062a6dac5210bb10d3e1a780268ed3011c6e946cb8ace162234bc76b0d2d15063be875a809f1b2c2a0804e849705dc12c824a8da314942c445138646144c20e8332874f05f46da43a3874e0e8c25246a98ed21b42345c68b0d5137d632083069be7127c1d74df18bfa299a1a4c325069137b632085a48eaf1d243ab46c580b206c2360c529031f05f40c7468581ca37b22f7c7690d81064e0be80490a56064a2a0c6850d890f1e193805b078e15041a841df8ac6077a2e3c5870ad715a42b584a48357141401381ab0a0a009c2f78195822e09ba007c17d0a52171c0ca800f04a11b26361876b0d9137be0be800d03291b660be81948d2b1b443b486d886ff0dfc34a46c7864a01242958346876705f428f818e86ff1da436341bd82f606f412c837f000e09321d6c3b3091e0eb26f4c7310d351d6625e842c8d071a0c36346f98d321d6437c46838d0637a26f6c5c704a506360be818c9bd705f4024852b03211d1e3a386b98eb21ae20f4c577012e07a26f4c6950141163e25a847509b1162e2c584e90b1d379e1008588809f05e40278207033d1aae3be86aa819b12841d540cb8196005406645b19bd2379c6d185b11b5137a66f38da69b2b0f842a48d949bcb17e46f24a5594aa15345644de79bce16dc2d78db09bcf36ac2d98dae9bcb16dc30f8c349bc7110c2208147012e12926f0c51b0bad377e2218441011e377604984a493731d7c3b086ec8ac315844dc8a290a96289a6edc7630e0b1d4c3824dd9899211ec1fc84d8937b278c4f7854913d926ee05883708ac315844de8549137515862a6854f148d157e2b084e70abd375e264840d08ea1172622c0fd02a90dc60a18160844b0894622436586e20d9422e4c458ae6169a621cc43188a11726eac14d004d0dfe29881a086f30dfc22283789ba70c942138527069115c60be852b032915be2b8856f094937460a28147004d373e23f813a9b9b1cd46e5c7710e3137260a680989b8f1dc439a4dc582fa05fc0ed4715899a117431c84a48c87133422e864309491a2634487149b87132c1a6838507ce0f2a2d5c61b0c91135e26483f3096e135a2d4c61b0b96094a154c5ab09e216a209ec1e303ce05242ba8577094904ce09e844902650256154809503d1370628d85569b7f053c0b14dbd908621042824dbb88e609fc3044db98286058a6dbc98916aa09dc5974db5808a06526d9c175030d) (q (ReplayFast.packedGroup 6 0x3ee6006801d01f9269e23589a69f6f1b543c08e20934f119423989a69f6b12a42114c21935611b46104fb3939e05b44b74fb182da23127d7c3e707553eb61f1877b8ef6134a7d5cfa71f5319c432d8b9a9f4f2e3c32c8b949f4b05b44c34fa389523c9a7d0c0e501f93e7e19684209f3b3af470b4f9b931205b44f74e618c2239842624f9982da27c27cbc73b09a53e563048f939c3a134a7c8c5e30bca2ee23c3c31d1d351b5e36b87869f1f11947c6c5cf09623c9a7c5c5e516653e2632c8b989f0f2e745cf8653172d3e1659785cf16613e0e251849102a93e0671486248a270204149810d1b9d0cee19d80fb0a251dee3bd87329eff173c3044f7d801a020a7bdc5490b813de6231870c9eef0f0c20046d18ada1b427bacf1707753dce30a82d509893dc619484a49edf19545764f6d883e3dae19583aa9ed30bb42d0864a9ecf178c30446ff8dfe1afa7b2c64f1ebd3d8e23e8f5e9ec3148c1a24f5f89723a6a7aec76d0c413d6e30987289eab1cb4752843f0c160d8407f82731ea93d6639387649b83041471785e7087e1e023bcc51b1c023702372c6e50ef13d5e30d864c9eab017c09d4f53869a0f227a8c0711e9f042c09a4f4d8e5a3a943be4f4b80fa04ca7a4c3830e513d1e223845b02693d1625083ae9e87149c1a34f4186961dc277fc4a908c20f7c1968efe9e7f12fc7208385017f0d1c29183ae817702ec05f80269dfb12fc77e4f3d80f604ca79dc1091c6626ec7154f398bce3bca79bc10906e13cd622d813a9e671c4c39c4f31821204ea797c0ab02b93b760858edc87ff0d341ff4f2d865617342144f2b88ae0f3a794c30102c514e629c85a69c4f0cb42578e2708413c9e73d84229e4b3af43104f23876a397c3174f2181820dc21b1c7371d4a0d8a78fc45b02c53c7624f83b09e3717b4180864c9e27199430885e31e253c6617d861b0c8d3c5e38986b09e2b16643194f138b2e18ba788c4850c5d3c3e0a781689e1b00fc0414f0b8e32107a2b7c6150bc6196c26243c58ade0f141c64e9d84fe3a72784c38907553c1e02183429e0b12e46ec4f038c2218826e6cdcd083d3c0625f8e6a8e1b0cb4210839f0e1a1c7277fc4211b961cd42694ebb895e0cb475d84209dfb050c0aa4efb876a16ec3aac6890ea91c061ae8701073d038e07181609df312e47354ef7821e009a77ac5e31de718442624ef182c2053c1834eef88920dc2776c7730c493bae29383449cdb39b420f45e1870a0f222edc5e109d6176a774c4b909b13b9e25486670b9e134c6e684229dcb050c771c4bd02a93b862b785a69d5b18542624e858bda191a71dc51d068937f62d783b4834b068c1374195834a06523bec77d0c0915c602485708efb10ec1ae477187060ed23b5c4850c4d1d8602383448ebf0e141e547538b320b6c31a474987021d162bd83ae8e7f165c1da473d8c2238ea398c05507951cbe01f804308551bd608b805508b918c61eb857d073e0ed4388870681e311e4078432f895a3ab209ec1810279061e2f38e8482ef145c0c3408d82ee0232126c2011bf909262b48de6833705dc0cd417b82f609320f0c17b0491067e0bb819e833b05dc0ce417982f20782191c323065d0cc6191833086670c8c19943b789860eda211c4070845107e203841e89a7130426944c5898a18c20aec4c702b918ce26286328c5f13143174637898a18da1dec4c307790eee26183ba876b130c1da43b989860ee20c4c175031106160ba81848dcb1bd4372472b8e7a1caa393c73d0e4d1bde3b586f68d6f1dac35b470d8ea61c3221fc761087d1cb63b0875e8e4b1dc439247098ee21c22394c77d0e511b7e3be86de8d9b1df436646e78dce1d1237fc6e70dfd1a4e39886928dbb1d2436e469d8e921a72272c73f09c9122639684888e571cbc24447298e521222392c72b091110fe392843e8e4f1c9c21f4edf8a6206860bb81a09caf130472b4ea3828604240b14635898a18d26ddc5e51b75393e2648e4e9c2711fc7514e11899e384a289c40d1c2100ee01d85129bef06046fb46c582fe1b124ddc4cf13750dc62678370844b150c11245ab899a16aa2d4c1830b510d061928340868f0c941a3409583020252073c41301cd06460be8190836705fc0d941e38302078a26ec4c909b9136626484d8836305fc0d841af82fe06ba0d6c17f035910be206842e88571034215438d86520e321a1c32506850d1619283448797132c1e544df8992137a1a8c32706a107960c081e483cf06040f343cd89960f321e4c4cb07910f3e26583ce8c9b13343264645899a1912324c4cd0c91094e0c1825284a3060c1284167899e059a0b0c4cf02c1058e26781628c8f1334323464b899a192a381c47b0e0537ee0bf8dfa83d306040f444d788f6135a76ec0271c56041c09a4edb8972136e264847b09b503360668ed09db3010c1d54ed78286045417e8169899e05a276ac2b71b73133c6dc4ed381d23b4625f81549d9f0f8c2be8d9c9d9b005c07e4ecb870a0eba764c0b5029e0bdc0b2c4cf02c9398673086089d8b13347624e37860238da763c4ad0c22178c7564ec5822a0c046dc4ec3897a03ec0aa443d887a04a2760c45b026d3afe265834d08b903c609b813b01e239a2719c4cf1c653ade19583768e07132475b46878d0e1c0a387c73d0e1d3af638f87768e031c043844ebb8e32) (ReplayFast.packedGroup 6 0xc946c385cf106d0b9627684f50aae05642be811b20ce368c2a4879c82b31e9408dd067064a13fc27684c70fde193c33c807f1b0a222408d889f116e224c44188b911760f4c1c1834b0bc612cc23786111e46167440b83750bae229c20385cf065a370420f88550e2e0b9439181591aed046e27a84fb1112168c6c284ed00fe155c32784c7114621ec44a88791132222c2a485e308de0f6c2cb834b1e2632046cb878109aa3a947aa843f1d2e046c3df487b89ea13ec2d184ed0aae0c942be887b1ffa361c454887d115a226c2a488a09b0f11d425a84289143165c6d0487b89fe13b420a85d710f5222619484fb064e13d41f89061079521ee2be84ed09ea155c19284fb0b4621ec1968d871b1a152445f8597114121ee442888910f6173c6c4c5971b55228e03f8375112e228c4554d85864a0ca425b83f707510dd619284ff09da11d425a907080ff0c9419384f509da11ec1fc837506ee01fc2ac48a3918222f419284fb09ea13b42ab888707c20cb42a48d8507e2228c2d185971b111fbe19284ff09ea13b48068fcf1fa2175c2ab90750fde22f44558897110e15241968d870b0208ec40147ef80260094010801b0fde225444688790cca152472ec5cf1b511fbe2be87ef1cba21f444285cf20ef19946d74e5d8afa0cb445486651cb91fbe1928d911b0e1994442823d0a9a1fba83ac4ed09ea155c27f85d7064a22dc44988831172229c19685cf1b16364c300831b1ac141ce19284ff09da11e4838c5d9085141be75e8622a0db0fdc1d5506b8c3a1292834c5cf18a5419e27d84ed0b1208ec3cb5065864a0ca41d8506381024162830c0b90b4a0f2282fc3f5075541763d1816d0f11416e3e285490f79207e40f88bb0b3a205a40fc59b0b2e207a43fc87f115d4166192832708fe0dea82bcd2f115d4156266840f064e41462f69050a02b11e480a5053864a0c9c03e847f06ed3c9679286750cc622fa792c8730cb621da282cf250cd6141477388bca0a3043422e504f82da1f12826c2a704a53c9628288b11dcf19c433288b298f72264444832d11591a1e1ed8e970d0e1702386cebb0e2e1c443864c7188c2134a629c4b11e4a108a621c4b508550bc60d182f104dd109e2138346858b195c16246238c46120c315457388d63b9a113c0910ae6089a555c2dd05ae2aaa40dc81b103a14122bcc53f038e147c0c8800b0361114e2bc850488a3314c228845308aa110c63d8c42989731c40f68c4aa09714fc0d750498d7a1a4c031504780ca1a4c35e4c7b83e631ea822c53f1c0d410e81d818aa08328641968a1480b301640d6503f807e021281ec053036118a63958628a0771a6404d419f809a067a81cc543036140de02681a0986719d43348c329bef048c031419f8a66067a3a3c5430d89061601a818483f315b40fc8df68b0b144481b87470b0940de01a8db2844f089c0f3503585d63f62819c47d1c9d40c62ce8632a05f0d2c1ec83b6911b223c4468026a05b11f409b4ecf8cd63b3a77ac6511de940ae1b9851d00860d1a814c46907b2134a813c469204b12b4269502388de15247a644338f061e14389873b076a10cc269502188f201d407c8134a03f03dc771501d88d20f943bd501b8b86092a80cc0430a3a0dcc1a24a7d8a96152453e501783320b6c68e501581ee10aa809c7510e713a66532854914b529565298e9914aa2b927c9c03f010d21fe458854910fd34be0b687c29a072cbc52b854b165924ae49588c902da236a65bc2cf059a275210bc217196d33ee7c9860a997f2bfc0ee8b3e996f15cc0f2407780ee01c401341d183a20632657ccb7195e07bc0f68cbe995f340c0f88cae996f34bc67d81f3196d4046578827f12e5403e292818ea01b12d423a8e9a8a7714ec2f8500b8ed60e7a804c9ef0cce27c2803cb9d0caa2e7a802c67117313ab62f18eaca00712ac269500189de3ffe28085d89ffb13b427f85d89ff70bbc6ea4ff989560f8c2694ff789560f7c2694ff5818202f40134ff393de17944ee4049808a012421545eb89ea13ec2d341b3836617ac2a1864c9fe312f42144fef895a12ac5ba4fed9fda15fc2be8a9a9fdb2dd42c08aa69cab12cc308857d08ea12d474d864f0b1e0f441c18f130efe1c24714839f1e5a1882089c14b1dca36e40a1816501f6044c72a4feb8bb2149c2154e0f88ee383a75cc72d0c1537560a58eb90167052c0b3816502263752057c0af0166009a7f4c23d12393f9e30a877a9fcb053c0b24fe3889211641bd4fe189f217720a5c14b021e058a37fc6ff06453f7e30482690c551d0e34987429fbb186c72986469fb70e0c1dc4ef7893e19226fec1131ded1cfe1f0838306961cfa386c3e1070637f43864fd9816a05927e7c4b71f9d3f5e2c58dae9fab0fc426e4e4788ca11bc4ca4c198cf2391a11bc2370b152c6e60c859b16353f4e17580b502cd391e78f8e9b088e11247234f599eb2182a78fc49309220bbc78f82ef0c8d3f4623d83f909bd3f3e1fb84dc9f9b184c2be86269f97030c0b24f759eea05727e4c4b902a93f1e3328667171d1cae39587769f8b17947c746b9859a07746a046998d721a627e1c5830c4d3f061c18b7e9f7f112474d4fbd8b9e2e12766c00b1d993eee02285298a521b6216fcfbb05be0b544fa4fbb93ae0b5c5844a1394260b4416e89d894270b6416682db1425))) (q (ReplayFast.packedGroup 6 0x3c0e2a784af065a39b2171c2e30b553ade5bc8f4116bd3ab608f871a977725e44c1898d0282184c16b8bb7872a1dfc77a4baf8b9e2cf25d6c5cf165122761ef87ff10a7184c7e1483f85ae3ab2392c5cf0b063c0a315c5830c550ffe39283ff16a604247578e4510a62eb45c785e51d460adc084837109562e6c5d783d5123e20fc05b889d1e752ebe235877b0c2a2d025d6cb8f0212391433d8e390286249c80f85db17322ebc1c78403217e3adc6cf49279d4611fc42ac3111c3d214e0848e451d5e38e475182b7176e214c42a8ba7177612ac23585e30c2a1dec1ef8bad124e3afe79d8e1287ff1c945a983ff171e2e6423590c30eee1cec8018eb787be2d8a1ffcb8f07fe2e6485f833b107e20f448f83131ba92f1e71c8b2c929302dc1b843ff87fe2e624a2c2ef016e05921ffc46b1c7242e459685e50c121d7471490c286f30dec1ff8378927702941e7472596a62e6486489ed171e1c941488e75217e176c08684b3071e11ac49d867b123e08ec737858b129236ba49dc46b0e4a0a4473a90bf0bb6043426384b30bda0abc15990c30eda1ddc39d871f20060f7c1ea893b1cde2f1c60081410c26101c20f83910e5124ee1c7858b096624ec47f894508fe160c6438ebe9293160c866493b9292373449d4725971e12cc23590c30eee1c7c48f8baf01d203dc3924baf88d6430c3bb873b20060f541e887730e5a1c7c5d78159097a11e484190730a4e17642808bb3a03e05140a38e69063604ca5d7c46b096642fc5d785e51d6a18241398f3d14c92ebe5d990cb175e107c23f807d069a3ada866cad91b9a2b1a865cbb31b9a2eb2392ce71170d0e567148dcb096611942e7841f072a1c926e6c3df065a373426950c993da3e945c750c78eda0b5c7188ef4a18b160c6d750c3855e0acc5a084b30c26189c860c583154542fe2e78b86872b0e5431050bd88f2420a85dc1dd054942e64c3827f16590bc6223844905e142de139813b026e2e2c02f80e9212142d607b8ec121671cbc09a50b184d2181a377c2bb0b360c3c2df87510ddd42362e7908ca15f166c7ed87550b793f6e2cd8fdaa15b3a5430550ab81e603ec01350a98c0a429e13486209e470e0c1a58f22a14b2d5c2e78b4ea1470c9c207845c9cdb119473650a18f9a05bc41c4edd843a08643264ec182b211e477590829afb112476e40e7820e039a688c4471d8132866508d7d0386344284fc18302fe09b284ec44d0822094c1364e8b888a3a2a84dc07d111a41621a4c37d06ee14741a4509988fe04d409b80810531425e48e816f11b1425623f815901ee0dbc09a50938cfa3a6a392c407095e1c92741c5e31d053c2e23784b3065a173c035cf0b06b901a6034800100d5181e30384350c1942461f085491c4d423625784652119423e2f2827920f7173c83d508d8a920cb4736ce6d0c193d6e0a08f5aa043056484190211dd5422e086807b052604ea834c46520d1069617f85ed021a0a4c0d247df8fbe1f840135089821601cc09a508781ee0552842c07500da3be2841c0f70eb136fe17b8dbe9f7f05940b384931f7d3f862748fe0a0ff0b2c83f462b896611ac26987351c52173c3154f238bc618542cb8f22a10315f48308622a0ff178c257907d8b9e386283dc4651fbd41e623d83ed09b141d62be8583139941c6259832d1b5541861f087750ea23dea385c46f0966173c1968f4d0e160e7a7bdc57d1ef540b625985cf065a38f480acebd083d3f7622284d89bb710b462185cd065618346ed835c9fb3045417e8db89f2f0fc426c844508920f2c25081609e5312bc7cf458583e61612784c4b31f990f1624783c49c4f118c7134ebb88c63aea3a9c5e70ea5308617d8fdc9427269c61042df85be18b4509473d8ca61cf274ec4731d3939ee32e8e7a9d6312e47ea4c71895231c2213c527084d0b1630882c483a301040e84e4788e6391a2e5c4bf1e1105de08a8f2882eb05d40bb45c98b9213e427985a70b961932757c1091ca1310e23a8c429cf7185415f84c49b830a44086902c898b178c2624dbd8ea217026d5c5cf1cf6107a1dac3d906960ed26d0c4a5078b024c1e24d8d8bc61dbc70b436780aa0d9c1a84631870612cc3184d89821204ec7198e6899030c9427f84ed097a41c263dc383205d228e451866f0cce21ca451c8750cea22f2450c1431fb1200e0a190348b1b08ec11e84ed09f60c940ac84ff09ea22346de84ed10f613fc2ef889f0b191f963fd8803112e160445c458d89f613b42c688470fca20fc3fd854b1b45227e41b85cf108d223627a84ed0ab1222627684ff09f613d46de487b89f613b42c487ee8fff3e5c3bb471b88c212c42e786670e36108a315c4b30c551fee3fd857d0b061ffa3fdc8930afe1fea3f7c4bf20c91e8627f84ed0bbd136e3bf82e59c5218820acc4bd2029046e27f84ed0bb221ec0ac811b20ce13ec27a84b91112211c172857d09b619e42d187a70f421eb43f78d8891171c0c3cf48898972046c833832506520ec43cf487b82b2419c27a84ed10f6155c446889f112e22243f7888a913f21ec1728846911b0c941948eb0911719941928d8700260094010801b0972222c446887908ca15246d48d8b0cf231ec2f186050eb60abc718885d11370b5c77a488b864a0ca47574889864a0ca4758889485cb210c3f782e490f711ec1f68ee88fdf) (q (ReplayFast.packedGroup 6 0x1d66195839e8727244c1c9857d16a518861f8858e87273c1415a87590bb642941c9811f02462d4c5a49091169d0e4e78284b308e62f0430990a70c4210e43b98f5d0e5a0e0c306820117ba33441f883931b352f065e08bc3211a2efa201c62120d21dcc5f4840317bd1d6678284730b1e0fc43ac812316a62d245a685490d0d1d661c784b91e0a11d47b0858f07e21d625f2cb5316922d342a4838306963bec6b3859b053e08cc57a475989660e3c5f285cd08521d6459a8b5316922d340238f090a920e0c64c876d18fe3d6a5f2c4b31fbe188c21c87730e5a18345ee83831eba2f0c2a48bbe97bb2f942a48bdc9ec343042148759008e3d827f4c67d20193f5e13c8f8e9e4f1cb478bc5e504f2182275cc54921593a4e28c855690a712cc4294e6b8b9e189271dc54907c216fa700c3d701563f6a6dec3d70156057478b8fda9b2b16ec77d874f08763ae26bcc6071d2616ea6b5c3830e221ca421b87708327024c0c94d598892320264fc4e71c01064e5a8816b1309024e0498c9f032534866b5854f18012ede5db8c2499ef13d427f85f12145338e27f84fb065241aa27bc4ef09ee155a66dc4ed09ea155a652c329071638aa64fc31f1ec5323e2e78b8c97ab051c24e810d213e428c37a8e2a9777153c5b04bb988ca3c9a1cac4c70282184c1ca4193863e064c2ed8b9306160e3c1ff857d1fad064e049831b02b211e48418527097a41cc07b8133026e010c085819294fb0cec8448193897a17642808e6a8127024c0c9898b12462e64782823d04760e3c2c5855f06360c7c53e8d6d1ae2160452a44899aba3c1c64b443f887e12225d2c27f16612ba6072825294fb0a1c5344a7b99321de46c34a7982b60eda1a2c36f0e5e0d12535c473020204a23b4cd7b02b633921bcca7d1b51099613282d7059e2ee2132cbd505ba2e9211bcc8f19dd064e5c9809397760de4049819321ba1da411b85cf04ca15f4782855f1d9a260c5308b5f06e63e4c0308ca494bf152c53d4769871e162c2e7823b123513ae6de8774846f08f486e419381263ef41bc409386f22eec0c982af071e03ec2c785cd1b0e32648068679097a09942be823701261da42758a5f0642359a52fd00d0cf229e2275c54b06e641e45358e5514bd024e1c780fb0b1e326480686791e0a0d1427484eb0c3a0dcc18c857d071e2ba42c783f1099212f42068d7902a2056c2528ce301260e321b9c54b1d3108de1c780fb0b1e17346c38c99201a19e4132857d047a08dc1b985fd14f30c642e68d871af229e44bc82d7131932661b68e3a94f3048c492891105ae35e480c8c9e86e70e3c0ab8265097a03ec806831b046e15f4118831919b6032c83c8915068a152428e8d6683270abc5dd8a7906f21734132857d071e3fa453190d10a9624745318193053a0ba45748321046a33da0c9c4bd15d2359c2af84770852064c19c83731a12156464c81b90a7e348267bd0cf1b01337659f814115fe433c85d452b8a560e9a53cc98508e62eec1328b950bc63fa453190d10a96182c3ad8e310e7a2bfc11a891c86f32eec1bc82650afa0e3c2ed82b30b160c7c6d7494d88ca39c2495c61320d11da61c786858566162a1bcd0e706f114f678283f114f10efe1df84a489b735640ad8cdc884b263413f8b3288071524396860c86f30c6c5dd82650afa0e3c29e8cf721a20de411b8dae86f32eec212838f04ca1da42be853d19ee434487084b3047a100c26d894d05d23834342837904cd136e0ab84db05ae0abc4954cf79ae243046ba453d8a7a24721bcc1cb039a0de2201c38f2182100c5b087791b2914f629e889b847a434229ec91d177609942be838f113611dc11e853d1ade2ba611d858a8a7b15f41c7876921820c6466d80d501a214f244dc57d071e08f453e855f1ad643046b34265a18e226c574830b07fe03a487c838f0b1612cc15790c3217e1ddc132871f0cf239c46d78bb78b062b6244dc30b07fe403433c82af21861db47188b9b11362d02574ccf70bb5099625984c704ca43942c18ae9157605045db50e584ca41a46138bcf05ae136a863c23b123d43068758db499ef0c2c87383fe977743a487290f51776430267accf5023a32a226dc61109b52eee157838f0566162c18d857d177619e46b88cf71b5e047c2e7898297772eec2e78b8d167a431c7844bbb8afa131c87d8bbaa1830c6c86050fd8cf20ba474250c1a1ea43a48604bb785ae2ba45db8ad8a1830acc1c7858b217e261c86090fb99ea047c6b750f988ca11cc4d450f79ace34240e18c98991f047c0918c8e99b7355c0ad8cdaa1a343444c250e1a1c22612088c26704de04441294fd785663ef47eb50f5a1d2176a5ecc5db1b5d0996309861117b1098e132826308b943ce2f6864a9ebb184c7ad8f5ca1e3184c3088bd489b7136c77a50ef88861292876c5210a4610ba875c4eb09f2161a677ccef023a3262874d0e521cf0c7c80650e5871e0acc2c5830b07fe15f418f8cf70afa439418d8d70a1cb047c4c250e38a9242c2870c27f1655437e7c1864c99e333c408e8c9ca1bb173c48d4f5b898e3d6a5ffc46508de2ffa86dc10d165543661c183d50b3a10cc31a50d78ada079286ac3d520051b6629286d8a14f429c30450d392f2214c4b350d1850e298a867cb3f05a62bfa866c5210bad432e25e84a4a19312f47f5cfeb0eb1) (ReplayFast.packedGroup 6 0x1c76158824689d70e3c20484b9014e11f4086871d216a0024275878f0f1913ae1c784090972029c23e810d0e3a42d400484eb0f1f422c48d44eb871e102425c80a708fa043438e90b50012136427583f1123513ae38e80a708123d8c23e84b909b2157c049867d071e043485a800907a21e3c3f38b8b096615f43f48b5f09d62cf23f4c54914bd1f9e2ed8bcf150230946098be51802164c2a784b307061db46418f5a8f1f17b417a82b11eae16443c787e70afa16f43a587111d6d1f9e602846f182d1e3e1c7858b0bb62a045f28c01176e153c6d1478d8506298238ec0a7081211f425c84d9021a42546ec853d9236002600480a708123d8c049867c89b7152c2a48a7480f70cb449d40098126105420480a70012429423e84b909b20f4448983f916a629f45a440098812029c23e84b909b2002403d85cf08ca101c2638f851732248c2f28279020a0fe41f88b67170215241afc34b1eb101ee053840908fa12e426c83d100f629f4004835f04f2243c1fc8b2286bf1024053847d097213641e8807b14fa00241af84db122a0fc4232857d0c1a29f4257908f14da2eac73e82330b362c2a26dc07b06be002420484b91bb215f4257908f121d0d7e053840908fa12e426c83d100f629f449183f916cd01ee004807b04f22cb203dc409014e11f425c84d900122e64232891f07f201ec5b1902d168101ee257846505622cb42f2908f20e2160c56340098812029c232841508fa12e426c83d1021a415400485cf17ca248c42283f916ce42dc2dd80e9210a04d2004c409014e0434257846508fa12e46bb807b0afa0024139813701d241bc2114009814e102423e84b909b20f4403d8a7d1aee15f408684650c1a0d7c26d80090526422c09b892901d224aa004c0a7081211f425c84d911de1f9c3f48a6f001214f226dc35f00f6029c20484b91aee10542ed85ed08fa1364264838f0292186c17a8f570e3a0a4c63b8da109b51c761e8857d08ca183453e8a5a86bf029c204847d097213641e8846500f635dc2be860d1bb2144c83c835f0e3918362a5860c8e3b1e343c788eb001223c21afc57d0bda0bd47ab85911af2152c474407b8812029c086847d06be09cc141813b123e01ec532435f9d2a029c20484b91aee119423e835f16c63c0c8168a71211624b21afc5ed021a119423e84b909b20f4417a8f570b222d8c781832d20e224ec21d87170e3a1c44382877106be017c09d829311e60fc453f4e95881212e46ec891e9cfb12bc83d862308761db438887709aef11f426c83d1173229f45b38dd9124529f6257832d074315241d0493b88ca12bc20f460d9d2a1832385c29314c51aae355810502820b3c7ad815d070224ea2a3c5ed05ea3d5a272c52306810e8623783a08813102448e443988fe03dc19d908902b20c943854409814e13942bb8409087209cc13c90db1cdd10e6053807d08fe024c1c78431087203a407a8b93170a0d34259894d1f1e101c5bd87170bca0e0c5958f5b1ad62cfa21cc0a708622e1423284af08fe01f409a810d17262cac7de85e514fa2e3a204c4e50aee029c1c7843917fe102413982790506298c79e80f517262d842ed8b850a8e2cac1a18fbd065a0bd41868d7688132ffc049840901d22e4c5c285471f1e17946b58b2a8813102463fcb850b9e2e4a3b7ce7d061d10265ff80a7170a1dbc204477d8bca3f7a204c4af16c2298c19684088edf1df45c98b6118fe2caa2a3cb9316c240b459f4439871e11e484184390b9a2e4c5b08b2b0a8e11bc2f282790ede164a6b5c6811c1929f62be8fde869b0d341f783488efb0a4c79e470b9ba2407a2bbc09316a1139627280930aee2d42272c093014e2d4421884e48b2b12cc7e14593896638f22bbcb93170a41fc5ca454788162cfa272c38f087211e484185cd17262e5459584b31c5910e623c84bd021a42d2218c159097a11e407b908320e6149c53e440b8292407a204c54f1cd9029e0498193014e0e4c4c543a1883e1c746e587050eba1df21c6c54b0c0d02a62bb838c814f1c2c1c98f05118900261eb857d070612cc26381410c2638f47ae876d0eee1dcc21884370872102420587111ad61c3c3968605076e16542c9839f0742151c05380a909ca00dc004470b87263aec796897d1c8e15f4259854907c2260c19685cf0e163d342428eec89d713ac7e64f9f8b9e4202796cebb072612e4264840d1fd223143108f2d12f2052430d84a5070225f42c783d10afa12cc2378549210217346c3898106563d861a587009e5b25f477dc4b320c23f3275dc393130d13ae1f084ea9b37152474e4c7f8bca41c260bcadd182e30142c0854907c231fa6cac5cf15f9334623a8df897cb42fc5cc434f864e0d3a1c9c16b072529ee13f8b208b7712bc2a48f9f1d76372c21d875d1cb10e4e1c98f0512250e4e1c982b1152e2d4c2c08cd10c3629ec13f8b5716922c84259854907c217b417a864d0b2216ec3a687091c52188c31385cd214a12143acc7591b0d29ee1c982b1152e2d4c2c0814916ae2d2484683e1169e244c1c7858b1d86163c53d83f117c933461c982b1152e2d4c2c084730cfa2d5c5a48b59096618442a485e3215240348524c998972424a63fc3831b292fa63968ea50c1a3cb41ae439382d60e4a5efc5ed05fe19325eec34b1bb50e4e1c98b5697870cac5e0c5cd1b0d)))) (q (q (ReplayFast.packedGroup 6 0xde43a28a5f0e2d10c6256846b14e20fd45848b48812b15b404a4395815e029c1ca840b1696176c85282b1152e1a042c590c4872b12b423580af014e10c45a58b35169e0e5439a84d307c62d4a218c4ad217a11e42e68b4b086240845a487e7021a0f7c1398b210d4717943c640af815e0abc0538b51015e0abc0b68687814e25ea057c0af130a02bc3438ba68d3f12fc2508ed91ba11a1e4bc84ad0c26050411a823b130e25cc4b3821185a607742bf82a50dca189a0c9c2d30b363dd2057c16d174e064c5b7889b167e184c0a084bf08e6131c0578fbd170a101c258815d01d20de483487171b9615ec394875d0702181c1d78b8f07ea15245b0415d896229c41fa8625171e438c5b040af967e2e3c34380e901f603cc0ae86ad0d5e1ac473286a30d9e29ac02f80af01b208d411d83eb15fe433c5508b7b03ba02ac2cd8210815f2cfc309883b107208ec55080af19b9057634380f301f603a459f8613020205745db805f14d61a7c36f823b0e622a825dbcb3f0282036411a83eb15fe433c7978b7a82bb2cfc0a0883b107202940ae80af219d1a1e5c7847305663b447078aa116c215fc2a4868717b91cc611a8cdc8d0f128441d883900be2fa43438b7b07d61cc45db4be981a601445db4bdd86360c7c6784bb7897e12846e8833f07552eae3098fed0c4d2e9e053897b014e05b45a84193974e064c23584b3014e0ffc1f184d30e6a38a40b6823b21a52e9e053897b02da064a3a2c57320d20f443a24b0b8eee1cec72b4a818bc618445404b098b9e12b4235871b0c4a03a43bb8a710e760f448134a819b561e341cc90a694e312fc5388ed094ff1c5c2bd8f5b07020eba538c4a10756189419590148b770f842dd4a6d9c9e111c1fb858f1e0a12e45388ed11f0612840a383ab075e148c2c483470ace002c02188ef0c9a29b406c4a7588ca3dfa538c67d1f9d29b610f80ce929711bc838474f86be1d3a4a1c94b127e0cb44a140bf817e0eaa4a6c3f70b1d24a625885398b9e38f2163c2c716110d861c283eb075d0bfe10e823e85e303a47c741a987a63d020d1c1a30bda0bfc13740a7814e05bc0b582f102ae029c0d4816f02d614e416585e306c2425c850883b16de26145378fbd170a12c470c43618616029c0d4816f02d614e41b0847d193114e65bb8925172a40cc4c64379896225321b0c2cb0bc606a41858fe906c212c483e436182d6260a0d4c0a702de05ac0d482f196ea248c5c99033131506a60b5816f014e055c0d49097214220ec5b7898514de31fc5c2846509620bc459585e504f23c5c7c7875d01d238a47688e3d02922cfa178c16f0352055c84b90a11076029c5b7816b130a29bc5c28c7f0bb612fc232830b0d022e3c7068b3f0a720fd415a823906f106a60b580a7098e06a448b88c50e0612dc23e891509b211bc1e883e9123e24642a4834b05e2246c203836101fe043448787198bca09e47ac43618b9e12c41a5846f1252181c1398137027603a402f894d0e320d82494c4b108de1d743b18dcb0e0a253474b80e900be04d2178c47d09b20f4423780f71bb609cc13c8e73121d06a60b580a714da176c1788703096e0fdc8198e4f130625f47238441088e173c4c385490c1a09cc141830d0a7209e44bc81a912ed14e625884071c7a1db43bb8f5b0e3e0e047b641a9896e133430d82f5029206a42528f571af60e1c1c285388c1b173c25886071cda1d741958dcb075625342508ed285e3029c0b58a6d0bb6131c4bf82f116da12e4782847d080e173c5b88b5b09b215241f88b6b069618348458929164918361e88b5b0a9229742af82830c1a3fb406a822f19ca02ac57c4a6d8b1e11d425a83d107ee0fc41fc897f0fce0bc45b88b6b16b603dc1398a6c94df407c23c80f702b2051c0a2833f004e39a47a74a6d8a922f7252fc3811eb501be19a8477069e01bc1bb4a5b9ec60a6a49dcea90c0d0de62af8378925712c471e49298bca09e40828f5891df12dc1f48fdd0bc11fa61f484d885e311942378b6d16b60fe42c741a98bda0d4c178847d206604340d2813b026e09bc0d4903e85e3258c1788e4f11891e362358f948eeb16fc3aa83ba8d13075c2af45d99df2042c6eb44eb8966402a204c7510ee90d7e2a4846f0e5a2fa421d8e5886731a2437840a782de0ce2049c279050a25da004c0a7081211f400480f702b212e426c8df90b9a0cac19c83d101260d7c843814916a62cd45a490230ee63c245ab435f88fa03dc1c78159097213646fc8527068a0c9419d847d026a042c2ec400981260ce40048b4e86730024053840908fa12e426c838f09d60ce413982791652056407b878d0fcd0ce620484b9014e11f4049835f06721fa407b8df9210e17340a482b50472247c48a9081124523ae1618ba68fd30ce42758009014e102423e84b909b20f443f488eb05622e2c5af8efb167923ae1c78b2916be3fb42f2853c8fd300245c3453d88de3ae219cc35f014e102423e84b90a7a0cec0ac80f71bf241cc19c8f510bb317643c7c5011df114f600484090972376448d435f89d60024053840908fa12e426c8093071e131c14c878f0abe1f9c29e83f111d61fa463a8b2916be2de42f2810508de0d7a475c5db15022f9469047e782b23b0407b804302651e3e04984eb0532029c204847d097213646ec853d02b203dc3c6c36f0265) (q (ReplayFast.packedGroup 6 0x198433b8c3097df30b43318c3697db2eb45fb865b17d92eb632e8c32951b2eb45f74a8b8706101c3954a89951219c43338a8a95132a243358a8c99f711ac67d4c2f8ca219946174e3588ca11ac5c24e258bc63e2a70ec46b0a92395c70e860481633f4c0588809100e009a6fcc823104202ec5784dc99b923a8a6edc19914c5024604881e29b930bbc7d482ef1f4d0dce1b98e990a9e2d8a07cc47901f242ca538cb9d0cde401c1778b54815b0abc25e840d099e050c4dd88031da242ac15980ad071237242ba84a488ab04cc09d80f5089e11540858a709baf133c0a1838c99e31c447188cf09b8b19e48064dbb852239d26bcc8551d45084e0cc82129aef196c3288b929a57050c0b24d218616024c6db45758aea0792689c4c309563d22681c5e70cc61dea2efc40d0822177a218c5e504fa10c2678c3bb077210ec788448f816e3e5c2478493079611640b04cdd852239ba284c6351cbe0ef2098c10902cd016e28d8c9f0ab900ae0158509073a0d64191405780ae016c22e813105352966256866b14b132d618d829a99470f5c7ed4c998cda3c221e2c4a10789320e2308fb494bf118452f4bff88d62ffa63fc4631e5131d623f9088982f11bc7aa4c018cbe40721a6c34d07552fee795864a97d30be47ab4bdd8a86169a5dfc6110c4d2ede209841104a102e62d080b8975b2fec32a8bf897572eac5d0866b17352eae32f86551731061e13d8186974f02045d34a7b94f625ea5d3c47f1fc604e2585c5cd217a4292584c2b1152d29fe1c48098871b103c7b8428385060e32538cdd109491bd66808d1903e232d21e6c4ad1c2d021637a8084817302e41f58385079929b66dd897a94d72eb459846fb8d3a1bea52fc4a9083d2966309857f0c4d22762658e7688570cfc21547418dee1d0244dc5cf0c090f9e1c283e71ea51dd62f682e90c951d7e6518d13037234aa367c6cf0efd1d2625590d88e8b111c79a47318a963a7a372c32b01d21082367ce6505491ac627b8dc48d5f3aa472c4427808e109a163c2c3058d1ab62a48ea6885b10ac775842c8d4b178c7504687808a0632315c3eb1e7d183635b81888aef09e459142118a9616fa057c0a716ae15dc05782110d0d02be81980ae8bd314742ac42258bda0bd47ab8271044a0ab22bbc0a7169602bc26880088a3315f41c18f608863041416c8e7e8807148c290842881570f6c1a580ab0805102e76680ce8807166c3ba43a182521a9474b421184220df60538b5683270f6c1a580ab03250cf67498519066d084610880af08e6029c0ab833d0962173c1be83a105622a5c536857f01d241bc73843a184220cf41be84b1080e02bc727847507ee1c0c25b8473014e0e8408f8e710e2e2cd43098f5b0e9241a21d0c5cf0962101c3068549177e184c53880e91ce229fc201437d814e2d4a19ec0af0422393c23a833c869b148c2c4434988e609fc2f28f58867b029c5a74211814e05b40048b4a82bb0fac3af40af815e08441a4834d067a0abc0ae858d1f7a12fc41c8b3f170a10c43098407096203a483483790af61c5c7ad8381075e0ec41e883f5171e0cac1d08b6082bb3ef4157827305222e142328b3f1656184c2f282f102b90d3605382110aee2dba1a4c0a704222d4219bc4f10b11084619b8349055e02bc19e84bf095a11ac205847f00fa0fd411a823b047a08441a68f4b1cde03a422c810d06f21abc1be8dcb14b22c7c2a2875d1d3d0d362e7807d047a0fd425f827305220d34315860c84232cf45c38afd153e05043098210881702bc19b834908161ab42c685e90ae603a4218882d104a184c58445e98d5a173c25f846b0bd203a43578b3707ca2d02357c3790e2e101c25686131eb60e043a245e987a2163425685e908620f9441646ad8b9e12b4235827305220a5435683d109a61e3439b85e50e5a340c30346ad852a0a4413985cf097e12b4235860d06e617a40748fa30c57179468145e994e2184c5a0440b815e0cdc1a4833d095a11ac5af840b09a61ce43a88b870a9208ec2e0857f153d10c671a8ed088172d7c1f28b86869b11fc256846b1f1e36ac3c680e906560f447464349866e11ac057840b01d203dc07a85e908fe01f41a6862b069202bc19b840b01ee03d42f4807d08fe0d3431584ad08d62db45bc83d509a610c439b8e6f0e5a04345948eb5047a2982315c4ad08d6173c5b68b7907aa134c3998711217e380411a8d948bd3102c07480a70c5615cc35685e88c5702bc20580f7095a11ac5af8b6d07be134c39c87511ef62e1a1a4c57306f20f446e583490eba11647378273052218242f28b2507aa2c9a2f4cb5b07ca2dc2218c27305221e342f28b2888170cdc1578337015e102c18d8f4a88170cdc15984ad08d602bc0538431081617a43158b5b16722dc45858baa8c5718ac356c3e307fd17a654d8dcd1531102e2f482b308d6102a2f4c31b0fcd10c6159846b0b9a173c85e840b895a2cf454f8b6d113a2d7a1cac73b0e3e134c20f83d11ed50cf625f8159217a41cc537833d1ffd0cde05780a7072a12fc2188149081620a44158ed1214a2d3c07480ef0ae60de438d83d11c4a18443b98b590c4613342bd83ad075e12641c38389070a38ac7348b4d021603641ec805b169211fc19b85e908b910c61ca84bf095a02bc053882910562cd45378613214a2d3c203843101d2) (ReplayFast.packedGroup 6 0x3c1c1f8cd8b043f278c19689e88183176c327821f0486030475c82b1054e0d740868d89058e3a644de8d7a86bb04d40ea8136854f042470f81d5026903062ed838f07a2193c26680e901ea0d0c153835d1d46042406083710c7a057c27784fd0b0e20d42e78c8718fa15f4196888086bb0d7420c42a781de133408685ed0526427c09d8bd500e2072c652826d04de327c153841104a50d7612a88ea843f0e3c1e88ddd0456069420c907504f2087c17cc0e911d5087e115858b0b42377475c835d03aa3d1c10f8e8b079e127c32682f90569087e2d0821f13ad0d764de8d6685870a0c7b1864f09a2002423e84b9108a03044f842839ec6193c2688009071e04fc3c786791cee0ff4161828304aa09e42f283f10a2642645c580e90c9e0d744758b811d4637741b882b701f2029419c8ca28a273d8c73b86790f1e04fc32782c305060fc42f28279057a04fc48d43f18bca09e412a838f07fa193c5f2909901d22e1c1aec4af17710a0e141835d028605dc596435d85063d8c32784d1001227b2141c13f12363d8c32784d100120a0c4f8814302ee2cc2141c4651ec619e43c7813f05860e3c73b83fd0c9e15f42e782831c2a050c0bb909901d2314c3098b1e8507173c7b186790f1e04fc1c78e7707fa193c268800913ba144c38e89b713be0a0c1348c9885873d8c32784d10012042408689dd02123d8c32784d1001227b40848f630c9e134400489e90bca09e4084800913e20af6257846506b904fe3c78e7707a23d8c33c864f08fa035406b90331e0a0fc479b89db01fe043475b813f015e0af420c82790bca0b0a20cc9ff13f2281450185cf14f90b0e05782c3144e28f44a58a48858702bc1618a41144a15f429e42c3815e119425782c314560d762be85cf1fbd0b0e20c8a7c857b28845178a31146627ec23785490696130c2038718827f11f47b186791d6e12e43278e7707a21e3c06b90331e0a0fc406a8f3713b62dcc09f8273026603a43868b96827f043409f80e901ea04b41a185db057a288c6038c231d2a0cb46b042bd983e302c6148a4d07060d2c63a8c7e827f055409f8149057a1c0460f8c0b185229345de838308c60cb41a584af05860c3c37486eb0dda1c443848ea503520e7c2d7835c8e0329cc3808a3f176a28445e84a7394722ec45e68a1185861dbc64c4701880e12cc261838317ae1ca4380861314211c063888383080e12cc2be8f5b1c022f245878463065a0d2c11987010a9a29ca5ebc4b30afa1c1c3b6839f19320cb45e442bd983630d45238c2317ae0af41c184b3080e3d6c72449dba04204d407489db172e2dcc386ca23183e302c614834b08c612bc3868c7e94472d942be8a23171131d638b87210e221bcc1db815b061d288e2598fc11ef1276e05789ed13ca27c42be8c750e9a17042de85490ac2288c119859b13b531d66e5837913d11e3e73b8f630cf2193c75080d51e6e3a9c5aa433b98ea11f4640833b0f1e432275cc55f03ae0764099436788fa0d9a750cf630cf2244a1b3c15901ee0d9c19f8ea1026930ce5aa8b4b00122782060c4cd02863a8c0848161017a18fc06090a318653ade782847d01ee407c1b381491d1e3aa611c82b49d4f02bc4f04e7991721f6c73688b69bbb0c0c7514c9f899a129438a863d0b5239e220dcb7f0b362c0a19cc339061d10661a880af14d623ac13c85e513e227a420e841b083236aa4fac35916c9276674c89f093af3d1c86f40c7913e210a047c0c7011e3772475c9dd1fe627c44f78fd713d10b1e16388eb13ea0aec4eb48eb85720b044ec42bd857a23aa37cc6f901411cbe2669050858f0af41634367897239dc23e80f7217a43243978ec1193e17141f483669c0715345b2408f811e050c06345d9811207cc2889042866f139c19b43699fc2380a1a8d0a516a901561b4805506a10d9e25c847d02b23204864872f06ce14042ec4ea182163be274cc5cf13d13a565f28b96810b03dc86485010109365658180f99b2a2c12042c10d212a39d407b8c2d01f20a4c04281349d2736241b883049b1304340848304877f246c49085cf1245057e0af83be81c7042409d8d8901a2038a1d9c1d307653a3617485ed1c3616a4323469585161a547324741805a142c1ac841d06621d042aa4dd3805e40dc6e98db2831f073c0c74e8783fe0742317c7111c621dc421d862e9cff160c2be8ad88fd312dc3f446e185aa39f43708f7290a711a41ef88531b8f371c8014e7d8c2642ea6adc313063e0c6c6ad4e378c223c52708c59d070610cc8184da19c16128c0bb43bd88760ef21e0c45b1a563684326413188fa045426485ed060205dc71b81311c22127426c845d07823a1a73bc47d1dd139ce67887329a2704546dc442d8e5e10b25f8c6110ca618ba2dbc3d52006344c399408d8b6e3822027c04f0119114e20784110932126c2294bed8a3a0d1a26fc47d09bd2eb63548e64951b2a345d68bed0ce219645f8418f83fe063a738c8a310de22cc33488b086133bc41844e6d8cd2029a732c5c302f506262878188869f06dc0c440f38cae2efa039c47f069e009c039837680df0fd419d8e0f066a172c079806f2155397e1758fca891f0fc42474c339c560552618d0bd02b2149c07b84bd08f204cc1a2858e985b11e421c8a6f204103ae07b8ee481bb03740754befa12e244a546ca8d17de))) (q (ReplayFast.packedGroup 6 0x12c45c88fbd1c2d0cbe6bb8b90859721144238e2a84bf0be412f865b14e23a8a12fc07905f23a8c084837101d6097c05b82b712420b2c13c890e8597248c1bf891a84bf04241b880b7122604241b880b712420b2c12f810906e202dc48d42cb85f23a8c15b82cb098a1e1439d846b18e2134c173c4ad17150b2e75782f90c220b2a12fc46b05f2178c757833b00f204241b880b7017a015c06189110f2e243c4838f731c561dfc3c0872d12460efc53a86051d6a09cc474825f1b96297a12fc54506560d545d3891481cf03dc23c8d7880f304241b880b70f2a0b9c17c82c306ba0cbc71182f902120dc405e805705863a8c15b814306d620ec59f8e2b0c2a387c09a8b9104e6097c38580eb01ce38d401386a500f22eea1b5c32f1d460be40848371016e02f402b82b706d6387c13980eb12360ed6491892106ff11ac163436b8f2e38aa1aec6630cba2e42197c10906e202dc490847f02120dc405b89151c460be40848371016e0cbc30a8910865f0be42f1847902120dc405b82c31d460adc48e891b0952300448f42e79d460b9c0848371016e244a17cc35d065e2d6476282f8865f0cbc23f810906e202dc3cb80bd00ae3a8c72288491c56215217cc35d065e04241b880b70f2e02f402b882905f10d9e762909886bb0c2c197847f02120dc405b8797017a015c7518143067638ac70f813500f2009c073825f21310cee0848371016e1e52197c33b06ba04241b880b7124604241b880b712423a8c1778e151d8a0d9c256832f16162d2459085e51c3a2d4a197c10906e202dc488890f0c26179413c804f065d0d9e1618ea3056e2d845a88b2b17222e4c23785e504f20c3c376872d0c12173485e8fbc86bb3a8c17782c3068a2e445c9866916a10d16538866716ae19d45ce433b82120dc405b892485f338ac84c42cb8c2a2d12163c5cf0bc63982161ce63027d0a6615384b316f22d7c1a5846f05322e342f18e19056e0b2c75189e8853319a41c78055170a400c39987350e6e1c44714872d0ee20a6478b8591167a151c59442a78966173c5bc8b5f07060d2c3348e6d1d323a8c0848371056e02941db87110e261ccc3c190291dea3ef402a8c8e8533164c4958b6c850740a42ce87330e2238c478883b484e31c5c38881a884c7396c17d861b0781077e77b8bfa83b7010409941d98cc60b243a441b39c9e3f3c2248e5b0cf9069680685db1ae904fe7b180550cf904c625583d51c2104b63278f62825712fc0a18f3b02a9032e16a859d0c2a18da060c45d06d604ea050c18302fe099a047c1d70ab5021618180c30c9a127c25183cf08b205a2040c4b10b9e399a038c0811b9d0176333867117e9015e0858f2080ab00cc09f8920809f173485e83be80670b0c042804f0286015485e89d90065015673b83f308fa176c7fe80f706ce1404864403388fa1e3c1618f631cee12e433c813f010a0fcc1f481a5009e050c251849d099a054412682b505323ae40ff810b011e01544de8ccd1a2a368c67280330bb1015667989ed0a922372027c47d1ec639dc25c86790f1e04fc161808507e60fa40d280c102aa03d407780f70bb6015424d849f0c7218f42d48ea313b2013c10285db049a0ad40fb83b103d608ac0ff8bed0ac235146668d151b46354c6bd808b006a1a0c0ef404f9d46055407b80f50486091406581eb036a07fc12681f720ca0ec404c834717da04b427780a10e2a38ac02e8271058e35fc0278d2680ab11f47b18e77097219e409f808507d2055407b85db01d21e3c16183f3034a0304327828300aa3a544ec8ea302620adc53582790bca0c3c37586ed1b961cb472c8b6706f22d7a02ac15501ea13341c6824503b2090c0fb824d03fe06d40f580a100aa0a4c02b81b2809f338469f85310ac6013a02bc4cd0c8218fc7498071094a015c1c480c880e3321c6238c5518da32342b185af0b0901560aa80f5099a0e3412281d9048609340ff80ef025604ec03881cb03b617b4137826d213a098c12984f300a9076e26681b30c823a4c0648389094a31dc6438c8d04f216bc59641b39d4626f2095c10b021a04ac6c481b303b5076627b81d703b204ec22a83891af902866a28ccd1a2a368c0458511006a36cc34c80a0850703dc2ed82051bba0a0c123855f0ac207ac0ff824d03ee27646668d151b46351401a8563011602841bf8178850708ac15a41a58c9e052470a82b10e3a090c0d2901f05f20552096c0f5025a04ac3588d7c810b0b0c06080851c2a2792042c283058603043c784cd010a0a9a141c2c3018204fc3c7827913ca2c946ee8130810b3d8c32784b91cee11f42068c8101ee42f4864833b0b9a05542e28143010a0a0a153c345058603043c78f630c9e0a9c4f28b6d1d46173c25882b70ede38f2153c3450586030409f8f630cf2193c23e8a0b17963774098824517460a9c2f282f0868b03045ba42c38f1e39b409f8922853304d409b835d048a0a640aa8f83093a2f7c397859f00a90a0e5058a3313f6288415c82790a9224ea060c78f1ec619e406080f708fa0e3c0ac84b91cee42f42938345026a04340848c3104e617347b1864f09a2002419d8e8f02aa052415a822b058e26f449d40c19ec6193c2688009071e04fc3c78e770cf211f425c828307da0b0c2ed80c1048a157c6ee8e990ac2106407a834307e1106674c838f1d1e) (q (ReplayFast.packedGroup 6 0x2b8c3288ae086ab199c32d8aee86772b7c7b78aea862f0cec3278a5b152e0a4c18b86690cba25c454b816b15de0c044e843458972137218bca9712de0c5c576865715d50c5e180831686772a5c197866f0cd22b7a197cae10cea2baa18bc16b139d023e1b6808e860f25fc2c1898a85cf087481c40ed883a03b2165c5550e86019a076c6fb01d90b0e0a18fc8854f19cc05742719e1a055212fc27118fd04ae0bb84a31e35032e05a8ed6816319cc0044079852217b41374073858601e402b883b10723cec48e405780f204ac0398057105a032a02bc0730162385403c80f701d2015c00c801f106a0b2c41286130e362102039c0b11d8a0a9c12f807901ee03a400d8021106e20ac4218823059611842f282791f19015e03c80f71e76246c03c8f3b00ae03a423084a905ce0f441ea891700e60cac2108dcb0eba02c476280791e76243c153830704be03dc49083bf1e2d0b9e03c80e904be31c439a8dcb19063cec07b83be816302c417342a78162042472282e684bf042475182a71c8a097a183c079105220ac79d891285cf01e442588491e762492153c3451d450a667398c7081630a6409581091d4602c43ca8829105a0c5c73740b1825601e4058882f01973cec48a40b1853218b406580b10caa248a065c47f00f20424267807d1e76416427f882b214638e429d40b1853202c406584a908c2015c75182b7122638e4757890f1222179c30a87490ef60f4417340b180f203bc07a810906e202c405d8f3b120d02c6010882b01621e5a14cc0570256198c14c83d107ba0f5415380cb08c212a441e82e785ce414c3cb42e7819601e407780f501d204241b880a51d460adc05d8f3b120e245c2ce80730656108438b87111c6218cc31a848507790a663318057025601e407780f502120dc40528ea3019631c43998cf10b3a0a64483880710123afc57b40cb80f203dc06542998cc631c43998e3106160adc7ec82f71bf20a647108826853312a4230862d05ce02ec30a882480af01e402b829880e703bc07a85cb00e504ae03c805702560a6641988311e762462095cea302560a64177834485f319543378b5885333a8c12fcfa914e104ae03c80f701d604241b880a51d460adc81487330dbe1c44718902f090e12140958eaf1c8a0bac12f8ba120622c1212fce3905f22d1c58382b31cfa2aa2095c12b108611a403c80f701d640a40848371014a1ccc388834b07b20eec81784850256097c07780f51d460adc173829885f33ce48188af085cf08147ec80bb1bf22124681882885332c0c2ce8b9e84bf377412f88070b3620f212fc84300f23cec490412b80f20f640958845108e3cec491412b80f203dc0748573019720dc41a8f3b123501e602b82c3021201e47578e4501ce249c0658b69172a2e0c5cf8b47171a2e8407583d91b92323c3098c711f021cd2065c05700f2249c0848ea305d639147578e3905860dc405282b701962dec5c88aff16c22cfc5c9832f06963e442ce82b30a122a8424386e08197042403c80e71d460bac7228eaf1c72015c1618371014a0adc07580cb08d2097c5bf883310622cec6e48e250c2a1dec183812b1231097e15b8299160629c459785e70505032e03c80e701d6015c4938ea305d63abc71c8af716462cdc5b38b650bce2d7432a8ea3056e167415380cb04be10ca153c82f105a0f545ad812b122903ae25482e680f3015c161810906e2029475182b700f22d345a88b5501d60a645a48e1312250a6632d846b07b2097c81787110e261ccc3c184d309061312075c2c300f22d44751834502120dc4052807900ae2d341618b5116b23b1484c8b4901d61c4439983d9204e2d5a075cc7b1dfa2d2a03cc057058604241b880a51d460adc0a180eb1bba3f6417b80b5213224941ae80791242246448a83d904be40bc38987831cf6244212fc46b0bc61214240877a80f32e445b08b2b0bc601e2075c057058604241b880a51d460adc0a1825f06ba03ac768829916f62e4457f8b6116de178c2ce834b0706142214ccea3056e0b0c02b835d0286407c14c810906e2029423082a716fe2dcc19d8b64854f12a42308143203e015c0848371014a178c17c8b6b16ba0f7c15342f985f22be457b833b87aa31ec799900285f30a0c0ec8b5a85332db45c48b8516f22bf42f1874881d70b0c12f835d1d460adc23f8e131c3e09cc075891b076a2e440408b9284bf0424751829904be0be484c830101d62e3217cc1431dc62d7a12fc25f05320cec0a182f902a90cee0848b9f06ce2d9217ccea3068a12fc25482f906762da45ad8b671d8a0f542e785770d462c8a19dc1091c264264180892485f3015c0848b8306ce2d7214cc25f00ae04241b880a51d46050c1a9846902aa129c25f84bd05320c1c1a284d30e661cd43888e2906760be463d82a685f32ddc70a82f886772dfc63d8b72860f0f641ef8b6a854f37341538b8085f32ce44948b74853312f425f835317122de45b68b8b07b20a6212fc2c30212050c5ca8b911d8a42645958b610bca01e613c815508de129c25f84bd16de2e4c5c2832d0cd236aa02bc2c31d460adc08483710186015c05e82f90c5a01e412f883b10722cac71585e7172618441978ef30efe38a419d83071dfa2dbc2ca82b115410cee16182f904be3a8c03c832f056e2cac2f38b931de61dfc71480e7170a) (ReplayFast.packedGroup 6 0x6c7ec80c906e110ce30a85970c650e3626484b902920e32210c2850bc629d220cce2912550ed6267814f07190dfe2e784ad0cce11ac540436b9d460dc417580c886bb32c465c81ef19890d5610d86c4869334dc1518d50853b15ac71f427b86960cb4318425d8b16159c2c484e70a4639042d341af8cca3e7a0ccc4630a92226a0c3c3b702a904de084894881c720341ec881080b3016411a8a8e80b3038c02c8a5304aa08140cc8137035e061c12e829d1a3909765298059026e08140c382cd05b62aa40a5825518322a9c69580b704ba053c7298e430c36089c15685c904a109760388ab915762af455b84ad0bca06062a58348826f294c02c82b705de0b840c08137030f09ec4b3418180e225a455f8103030e1b543c08f39154d04de1778aa9056e294c0cc805900e2179c71087810daa0974081896681c7016452980710f62040c13d88010bca08d43f9819901c60adc17782e104ba20147db87f881c708d43f98a5300b21ec413d817f00e2038c3fc831f026d038e11a87f314a601643d8827b030205fc0c1814f055a038c30d831d202e201209bc199059a34941888d2881c7294c02c87b104f605fc7648c2105c21fcc402831b202d01663fb8a5302123f4c547819901c6016409b87f51d7d0d261ee8cfa826f01c42af8a55064234b202cc1091fa6095402c8f3681c7294c09b81091fa62a3c0cc807104aa39bc2af8a5501c611f43fa8d6d1a3e19ec17781ae826f09f455240e38fea0424071813685330f742cb82988677015c4b3432f95ca002456742e5880e0d22171cc170f0107361a583d30b3638ec3aa87708367088c12140f387ae15f430880f30347165c317876c819706cc38180cb03460734268807115ca2b3c0048e6313990736381807100aa12e47829079120223ec4828903039a23f2147c72b1e1109060848dbe83672b2406584d100e206cc54b8e63138a0024560903311f106ce18581a3827e032e1208ac7048223e41208acb0482068c54b80cb1582393c56482a7138a2534562845f1f9e01c42e781b30cfa2acc762892b155a3c9c3b940cb8482068c54b8071159615f417182e5138a123c56183d701962a3c2cd828f0b7a1d2c3a687111c6238a43b88c9908762acc5f88fe505f62b32065c24105ca27141718acb03462a5c76480cb15662ab464c876d1c620b14566831786062282172c24112d6068c19742e3848223e2149c4650b9e1df2147c3d700e2029405a90af151d0a1e11182211a55090678288f483472a643818a9b034612e4782907912062a8c4808c19155201c454e81cd8c2215f42598f13034f1dfc7148626834711ec3818071034627444e384b91ebe12cc83c89cf139a41d433c89c913a63954789861113961dfc2e782e483471c0c0d18f0511f5068e26880711e0a00244804071834601c4328833a80e301c455441a380e22bb4572865315d501c60388355152d04b6391871700f501c6038828f025a193c0d18aeb15ca24047e78fd1201a162c568837f076a15f41968d5f076e3c1c0d38cef12dd068e149828f0c9e3f3c7e8900d05c60dfc1da832d03460c5c0e6823d0abd0736096828f0c9e3f3c7e8900d034e01c46ae823d14a9069e1db8f070265068e147864f1fa20dfc80683b51f9e0b8c1968071025a08f4529855f14aa01842444071851e193c03881a31d6224020d1c071051e068c23e896f025a193c0d38aaf04f6294c11e8900834f112422390fd05d243cc1378619043a2f720d1cf65051d01c6147864f1ebe0734038828f025a111c224847d062e09fc143836b14a643f417481a304de18640d385a6839b01c41478c1906ba17ec300864f201a04b42d0841906d617b487e82e909223f5474d84dd048211241e1826f039a176c3b44419851e193c13f8f63062d0b8e5698665159d01c61478c1906ba180c2fd86010c9e40341da8407025a0b8c3ba836b04fe09f418b8a531d12137c11e8491094e12dc1e8864508b6115c688874500e203a402f837f07fa108c713871715a61aac55a4049809214a2035c463065a0f4c1a5806a842b085404843f189620fc21fac103030d09ae129826a851f0a3c55343f188c6108a1f6c3f5075d0f06550896702da27021dec03f01f90ede023834282270bac089412d954e04b4147caa50cce2a820d7c1af00b206b427a800b016504b6327828f025a3d8c14e43b595b62b743328ad886ff2b245658665158d0dae5578ab10cca2cb21b3c68b02510a3e5528367051e2bbc19dc65915cd0a3e1aa8a97051e2a3c1b3864f0bda3da456b833b12050c5e4b8866512d90a3e18b828f025a0814120435d93a219944e6428f851e193c1ae864f06ce3ac456b43678cca2a8a1aeceb115a90c5e18b8aa506770a3c553864f201a04b4529866515b23f447e78ac70a9e0cec1e8834486770d2c7858a9a862f2404149c9030cca23fa147c355152e0a44327833b0bda0ba432384a3051e2a8432785ed05d2191c25181770522199c7d9428f95c225c40bb8366825b0c5c096828f152e0a4c689836a852704b41478293152e0d74334816b12e10cbe0b58a96825b32d4096832e86d7273c33489d086ab0d54573867315d50d56334835486bb2bac1aac66d15c90cbe1978adf15c219a41aa432f86ba0cbc1aa436782da27421aec66f06ab0c6c54b431786360c5a19dc33b06aa))))) (q (q (q (ReplayFast.packedGroup 6 0x36c21bfc487097e0dfc20cc877113210dc419888908d6435439b872d08323c5c711885686ff12fc2538487086e2224235883306fe21ac436887521aa1cd4714872516110dfe444843708d620cc1bf88ab111e184486a87351c520ac42ca87fc86ff222471184cf19ee04240b887c70f721efc13c837e890f134472d845b0d023c62237c46f1c8510de444807f0c9e19d421b88591e4a120678c846f88b6396a21bc8890cce01fc43388890cb6199c460864f18410bb617687d087f705c43dd42ed82e21eba172c54d1d2d046e192832907ee12dc1d5410589f613b43f782b10b1101fe03f888881ff173c452407f85ca01fc08d905707f6046c172807f01fe20cc2378481086e11ac32784fb09da19ec2c3816d02821efc3dc87c7059e0414309857d1b7a16dc3d982ed18f110de240883308de0f7423583fb0c9e046c172807f028203fc833816d0cf61f1c3df82e90c2615f41c18ff90b6e1ccc21b8c790e2229e2240c48701fd11be1fd864f0236137a1fdc11b05ca01fc82b846f02360b9403f8ee70a5211ac82e883307ba050427d84ed07f612242c3816d09021f1a1fdc0ff19b6366424383fa8a53046c77384df80fe03fc0048487112111be08d82e500fe11bc82b8ee709be002429444df823620cc07f807f05ca415c773814108d6419c0b687c70fde120630987bf0afa322c2db446f80fe046c43f82e51a5e01fc172811b10fe05b482d411b80fe046c07f443b887615242a787ec8877220c2a587ea883322b42e788c085d7229c2e788b885cb03fc2c6879685c70a4474641319166225c09888c0857b3064671407f81fe0a8420782bd099212e403f8c1905c901fe07f82bd06ea20cc27d84ff09ea13b43ed87d70fc2175c33285cf00fe1f4c66d85491b5219e42d187e30b2e369a03fc07f0f150af63e7858501fe0af4722845b05de0b8c32582870bd50b8e18f80fe857b03fc27a82eb09da133c17184fb0b460a8427f8143081e338c64085d7097e0af2175c2e3190203fc237823d134e20cc1758021003634ac11880c885d70adc3d185770f5a196c2f1877b0952246a171c0ff054213ec01084f50036112472283711b72168c17580c9047a050c267840f05c612f467142e38f42050c24082bd89da13d42ac8e3909f60acc33d85870fca32d40638d6f0b6242e207fc82b01fe0b8c20c855b09be19cc41d807f08761c0c3cc879f0bca09e41ba87ab057a246a21dc07f08761e2a2adc4df016214a403f888a8a531e8c244889089bf1e9403f88ae883303fc41584190ab6164c23f84df0a51164e0b887888ab70b8c235882b0cea03fc41980af091216142ad859321aa0f74449459388d619d480181710f7d156e2c985090ab5164e39a8e290cea12a429c853c8b0b01cc3e7457787ba1e9220cc585105603fc0b8857708321f1a2c2c2e3105619d407f82a1106612b473681710aee10643e187af02863b1424087c901e61efa2bbc43b0a51137e010801b099e0424751837109be33da2b0c4771fe1137e18180c88867173c26f441988fe422c84d42e390560b8c458883301fe158428488a908fe22dc458832909f613fc2078503064e13d4276850507ba31c439987351c6238a421988bf02de1f740a181091d4622f43218c99097e2252171c0ff1e0a1e9a07fc84309fe140c27680ff09f613d4419882b0d020b8c20c85050bae336c2bb887f11663974452457789fe140c27680ff09f613d4419882b0d020b8c20c85050bae336c2bb88870a92031c6d44577906620ac07f82e308320f745ff84ff0a0613b427d84f50a0a12b426987351c52031c71e4419910622dc45788b9114e0f6433a8c710b9e106439a42e3897a0b8c83987b685c705c441d428f8c26130c1c1828e81ff1324150840f097203fc17182e58286338a171c0ff09a220ac17187db116e22ec32e8009112605ac3e190330f490b8e07f882b10660b8c44288bf0fba198421987830e261cfc0b588950f8a40cc3d342e389f613d407f85a319b620ac419867305c61f4c3f183db0a92165c7918d970faa0fdc3c542e3905603fc17282a702d620cc3c4854907b60d2c33984c3064a11f40ac87ad123639ec2f1840705c50b9626880b110f205ac3de90330f3903fe41580ff110a220c33980550f7a22142398375110e21f40b585cf12561f4c3b98ec50e5a3c5c42740ff905620cc1a580ff05ca0dd473c83db0aee36142c282a70a921f843eb8f0b0fa9161626188bd0fba22a444a8613096632640a08a8a8aef12e4192832909f613b483685868ac7346466981ed1a950b9602a83750972375c009802501fa3e0a07fc8330696015425c84c30042006c2b1843b1bae0dd42bb80c9060636e422480ff1ebe193c17287c70f8a1f0c3e087b920b6173c13c82b912750b9632787a70f4a246c3cc854905c915de1b88d2b089218f47af456380aa1e240b5878a8ac305c43e2455b82e21f0229ec1710f8d14ee0b887c88a5305bc3c54513815e1964438450988ee320227bcc431f76361a0c9c1410325137e3128e291d5513162308dcc89130c9419484bf20bd1206267840f0901121e83387ee86d70424010801b06d512162cb827a890712cc203832d08c63d6c3838717073e187c20f4481897e338a237c6150c26230213ac275061d115e27d84ff0c3a12e46eb4433857e10ca21dc1150042) (q (ReplayFast.packedGroup 6 0x170c80d80df000e038415081a1033614cc29b820504b614d463584170e4e1b8c15286130ba231bc18a8df484b70ccc1cb839b0baa174c30985f50bfe10fa125c41108264132105c17b0086318c01e86bd0d2606dc1258c3e811b1264206848d04b5010e35e86931882010c35f86e7000206dc206820b04de30fc815836f1e0e319c7a18347074a14c463684e709d231a42fe808d0aa231bc2d78c6b044237b2137c035036e092e0268df68417310401a81b70416010e0218047187e313c026840e8417319435f86e70d7a1a4c24c840d091a082c633853104960d4c12dc0bf0685092e2a985550b7216d42fe8c6918d631b429082010d95082e206902b17da30fc1a9804d00c905ee0bd81858a0e14542ef8c6c800306dc20680010d861adc10585110a2a31a46368c41030a07ac1b4420b80021b0c35b817b869e00d4620400198c2096c0db840d02f61aa435a80011dbe068463384e1069e00f40178c63205630fa000c1b7081a0004026834f031230fc28b8c672056318a0bdcc6104b61134139844f032e09bc0db817b033a40dc1058c3f189a0344487417b98c2096c2268273089e065c13781b7093a126c24c848d09c610ac62e817b0496001c0cd82d505760b4c21b831f0c8e04b45034437893a113c0b189f688571134139844f032e09bc5db4419888243ba207c1b9005e0484824834e880305ac03143fb8a42177a1ecc40d2195031600d802101890f561e68c370cda30ea1e6c6570cc230d21e2c4bf017d0ed64a9865712a90e561ca8b97173a19b45aa4395872a2d5c1d0c66516a50e563398669173108265c5832d16cd05e62b28209033e1b240bc40538396014a1bfc201048501ee2e7807a81ff03fc1bf880f02361e4a1bfc0ff102e00cc40e881909720dd483c8813035e203207fc8150f2603fc405803302e205bc3d981370f9503fe3c98815006603fc3e5837f07de414c0b687b286ff1e4c01983251c82203407f87cb09ea13b427d8503102e13fc2828815101e0c940b687b302b2204c063837e81ff1e4c01980b701fd0e3601a85d8857b196415e4283807a0a0a035c4af00d501e60868078854f0c2c153406f891201ba1bfc4ab098907ee0fd86d086d708042c540a989320f1204ac1fd0129025e04b80a8835711841ca40a1814206aa17bcf1714d90b9e23883a085c3196474142258c360892163c4650b750af61eb8f22842319cc108428b8caa0f32002c5fd0a161a5414580050c1a1b6a033c12100cd0a0e28b86ff02e9014e02982e684c3011c07e422984521d1a120cd0d1a0e17e4685422d97563eac5c84191897610aa096c4cf094a113c0b140918122078c0a68164820b0acc10a80ff862634aa071c66d059238da042c5a10109015e07f88b28067015c01940c988ca101c261834b0259020e004889080ff14144574057855e015a019c0570066222403f808310de0e3430d88770a261e6a041c07f006622240418e6d1165020e02b803311120e3430d8083015e39b43d5407f9112228c01980af02de1e6a02bc07f104d00ce444803300fe03243dd805710c21f3c0a184b91bae183c0718859050a04140bb886706ea2134334885f0bca12c4084c5cf1d6629d2082c07f01921f3c02b845710c1038e3e7807f00ae032443084b90286133c20782bc8193032402b883a819300cc3e78375029e004c01284b91889020e334865d118100ce3e784cf021200cc04180c908fa0412064c0830f9e00cc757810900ae133c444886f116a19747118e8110a233dc15b827908be11e445282c71165020e3e78e1500671f3c02b888900fe218401984b909ea0424267847d214613fc2f884d902860424267847d2146008400d816302c20bf413080c901a63cc202bc7cf00ae020c2c6836b010710dc444807f1066038c04187bb10b638e442685e504fe0f6443384ad19f6152443141318bca040c391408385c23f9409880e30042006c064801301061344444883309ea13b4118821b045a15743c8843b080215dc0c8875e82630b84729814f086e1344444903502621e8444f8241029e40d441984fb09ea3c642d6881f1b61090627d84f50cf6169c7ab41319ab23942071c2af086e222403f88330f76038c43384ad0a12217c0a18e39109a179413f878d17720f540748ed110b9038e03f888901c6217c2e7886681c71734192856080af1f3c03f805710b216141fd4057886e2224419848700ae038c43b85e310ea12b4640844908ee21a41418dbf101504167118cf681c7015c192815901c60bdc450859281c7015c64084770892121c25e832502b214ec6eb860f086e222423588330bc614f4256810501c63b543bd410585060764082887880af121c21b84d1106613ec27f84f509da0dfc1da867f0c1e1064294805709be206c16481050261015e44485e309fe13b42eb883300ae090426f881284830764082888e80af10dc44485cf094e05c412080570f65090617b88a104821e22294c889083213fc27685d709a2121c33f843710da21d42e784a710160bdc450879a8833121c425437f890e12fc20c88891066178c294837f10ea076426f881c86ff10dc419888908d614a486a87331c620dfc2248ed51de914a627f888909da175c26884870cfe12fc21b889710d6223c2e784a7101e137e17b88a11d46164a253c83309f613d4102859d0b5a) (ReplayFast.packedGroup 6 0x45e08b812119fe07c4659412183e607bc65d41179996343c0f68d3c82230d740f881f319f903966c3876119a103862be866d0c45037e04581b903da05e204ec51d06c9023e2928203074d023650989a708c2119c4d840678cd6019a044c9a90cca26aa03cccb700f2277200bc6170c3617b408887750a8606c400b811704d501e616782d315e1019e1f18dc71e11014e17480530ee901962a0843080c7147428d842880a70a4403c82e31c3603940298132809b043466e404b850a262a021c34d0b1500e608a80b502d100be1f48eca805b2fdc5fa865117e500ae1b78f06801f19741e64007975a1ad2000c00118a207fc0008c5100561b040038c3f000231440158fbb189e00b40da81c7039e074c62d8c5f18ce0134298802f18c60d64033868d0bde068412a8259001e3172017c0010ae23142015c00700023144636802b005e073c0e98c5f18ce17f42958c67187e112c2208c6306f627d2017c0010d0e3142015c00118a200ac62f802f18ce147c0c7402f989e0004628802b18be073c6f58c63083a001c2278441026a112c22080070a8a0dec61f8c6306b2103408e89948057001c61f8c4f005a0004628840d089e11041398121027200ac0da81c703a6316c633804d0a62142c2fe874118c61b1c1a982ca8057001c61f81210002314424d8499081a112c2268deb18c610744b281bb038a316c63385791bf6087476e8c6b079e26bc4d48597133d001e0008c5103a200040ff8c508003000462f8007025e00aa003cc3f00c63134025802f00ca0d4c003904702e9001e02180070002317c0eb803880cb000462f86890085018e0038c65008630fc0178dfb18b606e402681750d7a1a4c0318065023a0d4c1ab8c4f18c6011c04640078002317c02181d7187e00bc00380d51bf6316c0dc81750d6a17bc06f831b0489001e61f8c4d0086000462f802f000e07ac6208089013a06e462d853f01c2062c2838517011e318a070c0892075027661f802f000e07ac81d81748087319c61f802f038605d435f86e70d7a1a4c6f4850f0086001c0f5800118be0384632817b18d60274032804b009a313462d81c9045102761a98c4102fe0e3c04e8089189a03547bb417f987e0d646318353081a0edc015417b8002317c61f802f0a1e070c0ba86bd0d261afc37380e118ca1ad42f780430a5e06140bf8c69063616bc340817a830b14bc0708c6500ca154c025804d0b66313462d8c6f01aa037c0e48321048903861ad8065009601346268c5b03920d54114852d18d616d42a94043987e000462f80e1008606d40eb81c918ce316c026802f02ea1af4349840d082601941ac8c6300c6046408e8261189d05fe206835306b2318c1d284e482f731bc208840d0aa638241ac8c6d18c6149c2ee40e1891a11043c34043987e000424e849b09321034225844d089e010c12280e107a205ec0e181b918ce316c0bf853f1bf63b7410e82190abe41142298c4d02c20f3c630836d0a36056c6318c6d1236238c47388e111be105c170417b805e127422781750d6a1af42f7869301be31340b0804b11ae10044764175800e07ac0ba40e1987e00bc00381eb007203840bac1851b650386632849908961ad435e85ef0d26037c62683cb009623c447983db00c9037e1028223043631ac0cf8c5a8087310461f804301aa0fe41fb8c4d0112037c0e1855f18cd037e017800703d6103434d86bd1b6605d4283834118c5010e246844109b100e661f844b0882070c0dc8c6718b6157c29f8042800f112c22080df02f6001c0da8039187e070c0dc8c6718b6157c29f824707f2010e2f483768073001c0da817b01be091c246844101ae1362003c00118be001c0178039187e04bc6274007808610341df819d0002317c06f80e102f6066c6338197008614542278a9714a636cc0ea81c904661af461f8c5b151e1a4c0268dd300ca0954160835b18c2319406a8007189a0834635419d82f6310422081f318d2393c2c5419b891a075c2af8dd9048d04be2068413025e0ef20cbc5310a5e316c63581c905fd05ee06f868101c3037c63780e1151a010c0008c5f093611343238645044231bc06f817b047e075c6338de504ba31a20bdc49b089a191432382210485038624684411d35037e000831b18bd010e636840d0bb500f655285cf153d00ae24e848d02a90006015803d18d2000462d844101be0384021830d18c208641b5837f1c9e1a02070c2af0499037e636848d088231bc74d85fb17222e743358b96808731b42068350807b00ac62081f3007a010c55340dd82e205bc19d89c0808707cc2068a9f18da173c552403d98820e34626802b18da000462d840d1bf6319c0e085fd14ce08e41df402b988200d40008c5b07f631a4288838d03e631340c586bd0dfa37ec2ef8c6709ce149c1aa8c63039600ac61f4001836e10340bd86bd0d26000428b85150a1e318c6368c672056310461f8035009a019403183530242109c627400784420c643208308800331040db800102f61ad42f786a90d7a010c631803d04161aec34e86dd0eae1bf40cb8273089a113c06f8c6d049609b462e825901c2138c0d0819d000e08140f082a10336313c08f80dc83371034209803f01fa0464039828906160c12070c411081a06f46f08c6681bf0adc0cb8273187a1014226844f049609b462e82591cca))) (q (ReplayFast.packedGroup 6 0x25e44bb897d05721794357413186160a6c69089211222245448789190a92366c15c84c307b60d2c377875b0262241c1818c72817b0c2c025813f123e06cc05881430cfa05dc690864f017a25fc4bc89771e120ae43b740bd8616012c09f891f036602c40a1867d02ee348425c864f017a11ec83c84d907a224644908911048e245c487838308e612cc78485e504da1ddc7ef891b0e1e17343ac40bd8616012c09f891f016219f405e8921122e24540d7891a83670c2c33e81b3061604fc058416192b239b44c4415f81aa058205ec58f06ea050c25c84c907fa06c40aa80fb02be36e405e8d2a82bf10340a1863d07b2057c1c5809e83670ac40d940cf8e1238a4275402f819e0ad4126802f045e0ccc1a081551bbe102a067c4470972052430d824502aa377c76680ce812f0aac04b42c1865e2732122c1490972088e1c283e90fd223bc0b4863b083106a65198e6d1819067e2be82fc816323640b588c48097012c185813e809712e418580b100960ac41bd82230151012e058804b0c9e067c1bd8ec517b62ef412282b912a63c1424783171816307c58e834b07b6166c18786e90e220eec0d480a518220fdc1ab419f809630d2058c0b100960d92096c44b0bc102c602589b4810b3c14268899d033e02c2025c30b0cfa12e4042864f0096262c5cc82751d8a248c782831701520b0459840a98286186c17d846f025a02a469542c196ce366c3b386f3061e0ae41608b1084eb0c2c1ae80af13e1067e2478317133626940e68974816326cc4ce80b112c102161bd830b010a0ac4111837f033d088e0e881b385f634ac0d9846e833f186c0a484b706ba393c1fb80d91da211042238ddf1d9a067c067c0cf04462fa2042c37b009612dc327827508ea393c1c681430e06163c3f4815507a203ec49f893112a21ea44a38549010a1bbc486438d84ea0dfe23a8e4f06b909d6185837b056a193c1bf8ec50e06391c49183f706be0adc11c8b99166209d4534437f86160ad4025870306fe05ac524826f145623942a486070ec600bc11c8705147606f44df437f9366258415388d286f70c2c33e43778e3e01ea154c0af05c2285450c8a170c220aa41ad436d89662db21b5c4650b9e12c410e42f385e634821b4c16b13dd0d960b58a4c86bf12e46dc844909b10d76472816b11a50d6e2588e6a86af12e477784d886ab23440b588e286a705ac084c8e702122392182c30511850d3e25885cf08ca36321a6d0ed0b110d0e00a8f7c868312446f9433b89223c72199c4931e890ba625f8360802f0ba400b402d805a0c9e1da86690cba255a04fcdfd06e100b649c89370ca224d2001c09f0006028a007c02d001e0f543348c38864724cc4a7866912a10c868098ff8863300dc37c83228613096c4f74277930a09dc59540b5816a0c0c7df421b946a086c51f430591a20024466430191ba238c2a488e085ff173c85842fd89662efa172c57f0b06303a149c293149d0b8e5e280af14110b865fc80af143d0b56057895a8597410450b42338c22118c4b7896d0bc61524219418d880608ca020c041031a011409942ad85b63ce2154cebd00f50a961d780d9071239a2017c4b7040200ba150c2a11602165c57d42a18b3216745be4229886a08a43b6429394a2292c51b81af14590a265f9857d17c509d63398731137209d2079c4b301e509be4ec89ee84cf12c413342038c36080a01cc2fd007102a624a80a8818311fc06041ab895206aa136c4b1052503ce32b80f282bf132c0af426b82320e4a098c47302610666332819884cf19a429c42658ca210820e6c6730399098e09c8f0884c3234c73688c284b70a144ac425984f22772129c16b13c5092e2b884f6848f247c2be8916829f053c1314245936a09dc5de40e5864e0ca40724243a01a246a070cbc301c1073e0e78e7f154d08fe20684030b8d074e2be81d2846715ac2c442299c623bca110c10b00da04ea10fc21f13c908767ce842284370cb451440b381662ea41608b0e81670aec15c8b0c810b0c0c042814b006602ca042c303010a030c22d8166843307f486b420d85f616aa105cf1905f6116c787420385f6053c15641d789e6075a0f8cddb1655079606b83ac83c310242de41d789f2169a0aec0b702b906f61ed81bc83a70f8c2de41d19cb6112472741cb8b7a1d2c3a687111c521dac1dc412b860204542f684cd07e605dc0958167093a128c1e38e0b09aa11720e4c1c9055236b20e4c1cb0392304c2cc8b14839f39fc2c08c2483972c6c61341c98b3a165c58b41c788d619dc2568613061e1bac37686f11c521cb439d86270c1616e426940e5879e00ca031c4b508ea1de403180e4837b11c403082e4812f025c25241b189de400407241a188ea430420180e4833f12dc44e4111822234dc1ae81ed1a11067614a8f3c83370c9c19483c90065065e1328a01141a0b44522418f83c6079400a801d09e213e40d8825304cd02ce05d80b2831718540ee82d50d9e3dca0c2c1e503c613a46f74049809210a20bfc17f15e60b44578417f85aa0b6c58f4041808206320bdc53f207a04346e7855e802f005c742417982f22a24542417995122a1c3328a82817b02f46fe417580ea04ca0b4c67d09b904e61af8772826b3754097c1431d8501de14a80770265042625886110cae0a142f181088243330468281ed1a61) (q (ReplayFast.packedGroup 6 0x246c0b5810911c5027e0018f5f08ea246c22f8143096e0c9c49184b1077e24940aa80e90439025e49f893d01022502043c0031ebe11240a1816308ea388c17983bf0536069202accb500c635d2028c5cf096229d41348e3c809729243348a4680330a6c6908d7480174034001c003063e00640e6805512f5000e00c831f0c9e014404f800300a2002c06b858e80170c7c00c804b00162d4c0288f05023212e4001809b01a2025a005c1cd00a23c14025811900320c7c001805f0c9e393c4a683f70236112422f800b01d200fc0a88fa10c56028c057810117c22fac1a88ecd07e2021c06c872100c60d9a051c119000601441fb894d1e0a046c005803f1d9a021c18f8ea900a20c7c00c81cd1c9e112472d89e0813f02bc5aa407b89620db2028c019063e244a025c31f16ae006603d831f003204fc0b0831f0cfa04fc0254019863e006403d80a900a204fc04f405180f6006400180a300a202140e640a9827e261a042c9b3010a26d204fc961054e26d204bc143013e0dc203dc10f02d6046400c8f050972000c02f864f01be0c2403d84750c4225342c7842d07a203a404b89e5096615f406786a106d211cc054843d1fbd02a62e68d8713c627944de89e7065612cc28c409781be05ac4f6407b8006006403d80df02d60464184831f1e0a3c1c13785db0232025c0ea829e812f087c6b0407b81be05ac087826f0bb60464184831f0cfa0064782800300be193c72783f70236002c22480e9007e05447668fa10c563e4c03d80d90536025c6b280a914520f6c51c40d9844a3aa204bc29b13fa27e41ed8d6480f709bc08c83090cfa193c523807b01520894596407b9e0a291c5138a0f147a11cc2e782670eee1c7c03d80970351012e00c8f050972000c0a1804b13760362054c103023211cc054410f82d627c406fc119003226ec001804b02863c1425c831f0cfa036617d82b502aa08e47c940a982521a9c17b40518032000c1fb805080173b4405484a100160f1200cc019039a01540584019800612e40e68055003211ec26c836f0e063b143278d21118a248c1238921122e243c13684730966179448d8bc11fbd03364d78a4304d630aa065c9ef02d62622054ced109421a7c00883c4814739dc0698f36813f055408783bc80a303441ab40198286006400d82708033050c138834300160064028809e8137026c50b409789720fdc2588379083e03a419580cc809734ac069835e805f2e944c54003805e0c7c001804b0c9e134409f867d00c63b14619402f84a60c7c25c800300960fdc819816901b2025c017409b942a28740d78a18812f3b14031ca7b1b6d00c611980ca8007012c18f8b5304a63c140e68055063e12e4025864f0992000c23a8c81129a00c40a189bb062e3b1409780a9047e0a6c15a81b100c63754320823903ee07fc0d6809b037a025c5fc409b992e35a46618d351a0e037c68f4097851243dc53b40318b1e0f44782894d0c42103402a84b909920b8413182230afa12cc0d0803102920ac404b814f152e092c50e8be703c20a6c2a382f50b22045c0ad81ca80632534170858f07a23c14310847509720ad41718031015e06ca018ca1d17c22f9c0808193045e2c4a001c2531e0a073402a831f0972012c26883510bb604740ab81431d8a0a6c64d81730d661a5c00180a9030e0ad46b081eb0062331c04d80a3073a022c6b781fd1a71000e1c781d1056a331c0f58002823b0734327804b063e094c2ed83511e0a015425c84d105c2098c13d82230afa12cc31187770e3e09340a482b1030e162c6c78ca90596049408e800908462faa126c2e316aa184c126427b84a6073402a831f07ee00bc06c413997d62f845898be702722f8a126cf05015e28541268a1884c70b544c94253863e012c489424d8a92091617f835a84472f8c0578a1683c30ac4125840d029212e4264894d0c42025c088418d881a06320e6c31f0cf9053e25a840d099202bc4a6814f13c106f611c84da836728541318a1681c30d246ab40cf8afa38a407080ce8273166c13d40bd925e39b446d404b80960c2c32780bd1e0a19f409f81b300c2393c1fb894d08be0364017814302ee123c0e8835f1a420ad415b8239061e1bb4396813912ee258c398898882730c3c3768ea50e5a04e41b9893b1d3a29aa09ccb6516fe06f4533402f929a0fdc72784b9005d01860d9830b027e3c1425c8061131225fc0b0897d07c2050c0bb848f062e02a42a48d21130225cc377897880c306cc185813f1e0a12e409c814302ee123c18b80a91a420ad4059806116b62cdc57b8b5d0afa0f5c64c859b03c101860a184b902aa03a4185813f05363484247854900c2088c0d78b79039a2bf2111cb6d1f8a2c92030c4b91e0a06840318d67192e15f4030823914b902ce5b28b7316fe106c05983e106960ce43b841399e0a12e411183690262094c1538285035e0f844ef89e9193211d409c4223861604fc78284b902920ac47f6815501d205ac4f7830913c626f44f282c707c227a42e084750e9d06ce185813f1e0a12e45cb8987015e0a144f6814302ee123c5968b7d0bca06cc4a68ed105e22e1a0d9c14302ee2cb4081828516c60c2c5b880a907a60ad40aa80e9047229941b9806105cd04c60b589e4817b247c185813f0cfa12e432781b30162050c0bb8d21017a1c0c11181311312) (ReplayFast.packedGroup 6 0x2a8208ec25d05d1046e6258c58821f159c1a640498ae20122084cd1b1b5e07cc66a410382da2632080c46d204903e61928e41006503ce06280e4806300c4114806681bf0f8c63840d99a4a324c0df8cf8817b027c05e40d3836e3242067cd171ada06fc65340c18182157a065ccdf19b206dc66b40c981960322066c3ff16e1032e0b688d881933ec44ac40c38c9e3d8c05ecb931f8e2e4205dc9630522295a05acc2f172102ce1fa82db0dae3ce2032c0650e6102c61b98a671c062e5a054c66713dd028e1ef9026813f027c8028b9c813f19ac3338b9681370f942a48cfa812f2adc55a83e71565024e33886ac800b070400240898cbe0a62043c09314f5018e6908062810b19441a740818ca20daa03dc17b209501ae06180330175016611d823d00b1018633581d280ab0244699404b997a07cc680403d8c221954756834e803319ac00c402d929211640ae402b84f2179415d81c6803312b452c83dd0ffd003e13f80511235002e05b815d08b2059a004c3030b42030c0ef4003801e006400184d100160acc6e28c190bb6162c0048aa700e200f41608fed1b5d002600582b30032162c0078dc50bb6000c7af8447055e12e42648061001201ec2c1802d1b5e01ac332802b1d623da4485804b125d00ae6d78665068a30646e28edb1ec60ff4015808912be26444cc8087134500ae6d786651b8a0d1460c8edb0056363c10d808100aa2f42040c32d16c901ae2c18daf1ebe111c1a28c191b8a3b6c25c8f63099202047588f69121224b4025c06b009502066428c8900f60214040895d131e265c04389a0810300ac0408d8e810b28f45e78c130c2605041c1862881030cb45b1402b876e00ac67a402d9832371476d8f6309a20efc74a826f1d62025c5a1802d135601566e28edb18063ac460a8101032608d458c402d8282101c5bf808116c90026030800b056600642c5800f1b8a176c15780031db63d8c0168085001226cc4d2899b135a01544da4009973a000c007800b055e0acc6e285db0032162c030802d010a00245c540859ebe111c25c84c91d623da4498895100d624342c0804b83ba3522004c00300163b6c268800f183201844f8800902020abc016804b16ce01545c0404b9812012c60e402d9b8a3d8c1df898b1b8a30641378101173a30646e2826f098e3a542c08eb11ebe117c76d84d1001217cc5c0802d180a2f4c0c9823501f100b620384af041200b45b3406180160acc00c800f000602146e2858b0bb62dcc6e2806116e215fc83b408580322dd2035c441027a15d46f1406196da173c5b940558a9201aa025c06100d5002e02a80a300aa002c04f8f050032012c5ab809b074202ba030c5f70191012e02a80030016027c2ed8f63001e012c3348e6d04de096c6ba829b053e3834754404b80aa000c005809f1ec6003c00c80850096000c7b1827500ab000c005809f1d623c1425c800f0032050c05a815501d20154054806102722fca030c0190016027c78280031d62003c05a80551ec636846db848100c102a661a8c0b183e30446148b1d0b36097a030c39501662e5a02ac00b013e000c1a28f5f08920dc40698f63001e368414d8f05003212e40a181870bb60e5402a80031e0a002c7b1800f0032024c0308d6304122dd204fc09f126a02a404f80031ec60d52051c0031ec6032c5aa409b8136286a025c67302d6012a04fc0a900063d8c00c84d1072a027c00480a280ab0d4402a40a9924212e400c800f0286000c76d81871ec6368448b89130536245404980a9065a246a054c5db077e3582051c0b113c1027e5a5813112fd025e33280088103021c14740318ca6067a016c38306960f4c3918707073d003e016800f1f0d00b60018019001e00b41a283d1201a3ac4782803105662e7c0408b6d1852308c60a86110346027a040cb73173a2e5c5b2848516fd00c65cf8b7316aa2e745cb80f316fd00b6490800f801e00b40188ba10cca2e6a018c6511f1100b6001900d0bb63d7c22482b3055e3b6c7b1801909a200b47588685010200c45d08c8f15520b946d7408196da00240e78daf13b23f4c0e44031a01a176c040807b069e0dac2e78daf023e0c1c018408196ea2e645b38b81057a2d12016c3bf1236249448b84af12460d3c1b58e17023e1ddc1bb88ca801f003c001900d005a000c7b1801909a202045bb80cd0012239c78282928103176c01684b900063d8c00c84d101023c1405782a91c8e096c4ec8f670eb638c473d89df0292061c10f8d9281030c1448d8353122500b6016814300060d147af844902bd00b60018f5f0892050c0b182b708f6006425c8475030e246c2ed802d12260efc6c9809712860cb40408b76810f0e0c1e98482801f003c3398086813f12cc3088bbf0c4a160c01e4019800612dc7448018810f199432c8bfc8033000c7e7800309ae006400182b31246248480683bf0bb6247c332891511ea15242bf8da9067a36ba00cc91300322344130801911a2234c334800309ae232c1a28f5f0286021c224847502c62324467891b056e184c2a48081048a235413c812b118d0066051801906ba19a41aa40198146027c00c835d0006135c1aa800304860a1473680bd0602184c12240198006383400580188147028c191866d0ce6254a051c0031ebe11d41a2809f025600662ed83bf0031027e04f8003201a)))) (q (q (ReplayFast.packedGroup 6 0x2d4c039816f13d9015e02d809f00ad016e04f82af1f4a27b448f880316022f1c15980591682016c048805f863e1ae202dcfa513da247c4018b01178e2e644c382ef173602cc11e8a6480af247c0048b990566016441e807313da015c5a0805b170e29bc21c8b7110a62d8a02dc30b09a2016c5cc807313da015c5a08613097e10545cc8b971d2a1c6c1ad80e90eee04ac768405780ae0abc5a9405b819a2e5a02bc30b02de2d4a026c171130d00ce0b889588037006c5ab807313e22e641538b9c804b0ac402c401b8012006c5ce8003172611ac1488b31052a29a44228b99013e152c74f87650e763fe45ba8a6f0036000c5c9809f173a11ac5cc829116620a54534854b1d3e1d9439d8ff916ea1d6c36985e504e603ac039809b030227c45b38b810862370c582401b856608f40208a69108a01cc11a89f1160a006c59882d91732009402d8b8b173a119403240258c9e3d8c04f8b92803739d45c5804d16ce118c11e8a69004a37040998b93173a027c00d4025847a29a40268b671732153473a8235160a01cc4f880e901ea000c5c980250c9e005c5d5402597162d9c77f80ab16ea18ac5c04021846a248a00dc009108a017c03e806d00ea2d9c780854f16ea037419683df06c5004e30a90bd0ca23bd43bf8e2906b62ca413e823114c10026009800906ea1e8c004832502b2004c2c9801300361e6a009c1390036004c0048033064a0564640837508922524092401b80420acc009800906ea006c43d80828043002419281590f6e006c0048c8108920024192815909a205b4038803312921f3a00dc0091902112425e84fb09fe0abc722861d1bad004e327807f201a0026001812f001221d4439886d0b9e022c4358e7109fe13b42eb84fb0b0e1a0472688708013006c00980ff0116015c09e812f1ce213fc27685d700660c9427d85870d02008445b88a70262224c2358e6d1b2636bc1cc84d30fb61cdc004806b0e5a22ec13287c28043009400d801301fe022c0104025825e1a04276808b09f6161c00d8e7109fe175c3fd8128804313b427d858709fe175c115822f111a1e443d3879f1236152c2be85cf1b45006e00980ff00ae04bc73888ab0d021eac11780f88027006c10284fb09ea004c2d28591025e1a04276808b0b0e015c04b846b027a39c427f85d700660c947368021114e04c444987db1b2636bc1cc84d31b3e1cd41e18e290416099c43140219cda11ac019817100421f543cf81370f7d008619080608037004c2c88057012e11ac045812f1ce222e444b8ff907c61ce43a882110b7e024c3f88545110e418c29e4013812e04bc73880e5018a1eac0198013004a008400d80b7015e1f7a062c0e5033604bc34084ed011613ec2c380971ce213fc2eb803309ea031405b83ef0aae39e405785b10b9e1f5a062c12f1ce2015c09e80970d0213b404584fb0b0e13fc2eb891b040a0394062846b03360f4426987351c521ccc71885cf04ce36bc063889310ba038c1068898818f15f43d24097840a022c02b812f1ce200cc19284fb09da22a445e889508c2161c34088b71d9e3fe42be87330e6a1ce46c88e311c521d4419680e31932018444288bf10ca16441f7820d01e5022e27d84ed0fde16241c78013065212fc04b80bf07a2031c42184ff09da175c27a8557025e1a047388da919aa015c09e846b0876134c0da87351c52022c43888b9114e099c158886281170c946c9850d03d6152418c82830116346c0fa8d4e827b12a425688aa80af015c09cc7ef09da13ec6f34057912222c402b88b3025e39c427f84ed0bae13ec45785870d023932097c2b3108e04bc43d87fa825f0acc27d84ed0b1201fc097413185d622da097c31f09fe13b42eb8129818e36ba07cc8b909f613b42c48033064a03e43f288971b220f8c1968d9d07de221a03fc4ff09da13ec28184f50a0a01fc45c8667116d01fe27a850309fe13b427d807e824b020c09280af05d9049682787dc810722c404187d881bb11a47fb409780660c9419484bf1f5d01c682e878a80d7004c012850300d63cda02cc097024a134455480dd152e23d403883c11d8a0164549407180e6270447a80dd152e1fdc3fa8aa7055e2a540388a9f023b03dc5d940718c2604942568aa500e2101c2e7835b0eda1ddc7ad873b0e3e0e046388a5f07222a6c25f81aa82270f647dc40e78286397c0198112812f23d409280dd152e025c54f80e702da0c4c4e087f70fea04d2073c96701ba2a5c04b8a9f055e36ec0738aab11ea037454b8097153e03dc0ac8071033a294c6f587f500b703dc0ce8159064a42f423c84bd14de10e43f3842d063a0c4402d8ca081cf025c54f80dd152e039c4e040dd81ba049204bc125012e2a5c08e817112cd047603989c1012e2a5c0b78124812f04a454c8097023a013447a412b894206aa08ec11d024a05b44b3411d812e38e44e04097855e2a8c5498129024a118425480710bce04ac553861111ee01644e182dd0ef60f8c1ee8ab5012e2adc11a811c8257179c094812508c212a403882d11fce0f8c1ee88f515362a7454c83e705d2370c12e412991ea2a9c0948125095201c45518e570e6638c40958aaf0ea638bc5488803139d04ae0928aa3154e04a425480711cae1ccc7188e39139e1cf411a8a908253049425480711546395c39b872d0bc6066455341258006) (q (ReplayFast.packedGroup 6 0x1e0018b93004619440068003000d005600480650046006c1598015099e12fc15781431c72200c0aa80e900ae00440568029166202045944029803632d432d82b300b200a4017817f168a2c140ee8055062a34ea014c01b0102260c32d827f02fe356a00ac0650046196c006c023001a005400f80278566016418f801d8ac61bd40f7804a802b12fc1598571003e0ec42508ed1047a1a1a006c2af097e0acc0f4800d0ae207ec1d8400d80120acc15781e90022006c02c8235047a0c4c18d81e3043215d40c78015001a00740a382df1e0203f422883d880472e840018b950046006c4c6402382da0024333801b002227cc0568e390bb632d46478425063e35d200dc01b052a009a00dc01b0046299a00dc02302320acc02c802704e6004405d801b14ca00a401a857f04da298201ac0090239009e01a80f7055e008c15980590006009c00a810b0442110422184470bb608d411e831f0002078c34380c102f204440488df10211009e0048035002238ac0a9815101ea03dc07782b3046a0194000802707120fb420c80bf01ae115201ac00902ea04cc036806500223c02014c09f0185008e11a81b505660c6c18f8041004600a40da807f00f6033c01a81c10386327201ace911a1900a618d80010012034406b801100ca00d4004806503ca0acc18d81b50082008c008831300ea3754068807d063e08d402c801d020e03c47a183470212139c274826f207a079c065815b022d008e18d831f00ca0c4c001801f0046035c068803b005203bc688403b8012004401ac4bf0549008e00f82b306360c7c0328313000608d43a28133006a041c0858023004f0024008849f09460d0419d80d5008e009c04c82ab0ae900d611a80030626019418d831f003e04cc3a28e6f027611042218479006a1244251833b06c2011c1a384e71dc2192c11640358006008a014c3410047191c116401f86360002005c2af00062cfc5ca82d705a227ac003ce39165500160a58e2304a2080a000c2b300ca016400180010db207ec807808f003e00a4118823d097e0abc01181550286027401d400181160acc6ff90cd00b600042b68e3f063e025418981f902ca001468d8d831aea33a46d4815b0382236411e89b6800b0abc10c8235077d0006159805900b60c7c6ff808b219a000401a800702360abc002803f1a1a002c04885fd168607741df82351b2900fe00282b300b2016c18f8dff011643340008035000e046c0f68cc9001602440e085fd14ce08f41df400b8012019425f82b301160cdc008829d02a205140a3809300ee381a002c2af00ca12fc159805900b60c7c6ff808b219a000401a800702360134189800b000a054414e40359a3607b466a400b801607b4686811f19d5002e664811f1959001e62481ed18ad001604880050bfa09040f68cc8800b000c08c808d16862e445ce801902da2dfc490800b04dd000602d82b300b20c7c08d8dff011643341898065000234ec65e8d011a82353c01a803b02a2001408c8123192a12fc157803f053a2ba407e80910242036c0e0818904ae001a002c2b300b2016c18f811b197a340401a803b1bfe022c8668d4f0626350469d800100ca054425f82af053a2ba4048812104ae001201dc05b056637fc04590cd063e353c69d800100ca0e3c676811f012604cc01d8d430106025c1df403b81da00ea04bc4a1092605d406b807d017d024e4c1898b0b9e2622045c313063e016c15983371bfe019402c840d0976024c876810f011616241248649074a15c42b6811b0746025c7f5409d819232fa04bc009056615c402c831f0236019419f8e0f081a0c4c0088445088e112423c85e1013a02440588231047a249415082af1ba235cc6a68911124206540ee90108127019425d8313063e016c15980590006023c0498151012e112423c816300d1025e201818d0b1215b408d4093846a08f418f808f00ca016c159833700b20044157806f0432381c0588091999e345c0f68d46811712ec6da842e8107148c12483a30b1501fe06c807f0376034a03fcc9d03723432034c0c91239019602d82b3009a3fb40328685006f0acc2b8830b06360c7c74383b31ae236446d28cd3195600dc28681c502460d64034868f0d221bdc36e8331051a10542fe8bd880e33e644c5406b855e0412032c2b300b21a140268fed063e019402d856280cb0acc0268fed0d0a016c157831f062636041598215042e34ac6738dad02b6083c4ea823511b1016e00180bc8047122c24b8154803f023c0ed86d880230044414801f0046016a030c2c91c96038a02dc16f0f99008e00f807302e21ed200fc0031071004618f800310722114030800909fa008c18d8011003e13bc28083130142208442282b300b2060c02685890afe016c6c040618cce210202dcd5504ae35c2024c049058638e402d8b0516622e4c166846d00c200247fd892280c30b0c5c98143009a2e845d58ed10c2a179c5ba8fef1f59016e082804d056601642bf831300920b0c71c81430296081c0aa84bf0d0a0acc02c831f06363c7c11b80e11d0e045c657811f045a0a8c6764049801238e40a18073099e0acc02c804d049e015c1898d2b029636e407e8ff50892000c25e8049031a045c657831b0222049c12b8b3116560064593405783d215d408981e2809b01340018b8e809b015c5a9804d00ae) (ReplayFast.packedGroup 6 0x940088009169e0014003800d001e008c0128b571c462d6417c8044801f001c006800302ae0abc5f78b5716aa199c05740078062001c00780130056005a009c059168a2d0c0088e3900e60bbc65a8b1f12f2244413f8009009a00045d785db0afe35ba007c00f124200c402c800f173a001c00d898908da05b40118143128a013400c8b7e801f00c4007801b004232d402c801d00aa004c333846b009a01940008a59003212fc1b083af0eee26041e8873b020100860108030803b00c400e80219c72005c0b6831b002600c4007801b08d6016402680650002006425f836113010076018800f003632d4009866700b20134000857f006e009a009c031001e006c0038059131605b40118e3905de200c598806b00b6017c582400f9246199c01880070026008c722844900e638e448788c5002a179400788c4802711ac01884c102823ec449184ad0cce184c02786250eda1ddc39d871f204a0f44009891b080e297c394832b07020e4448b84bf003e0ea2009c03102b2013403283351cae2452003c031003a005c00389250036040a003c031003a005c003816d1312006c49040078042004c018801d002e2eac41f80070efe006c6dd8e29077e0a2c4914021806200745a18b470052001a009c031006a006c4888031006a006c490803100b2007400b8035003624940a08bab1c4a062c00980211609004e018801d002e016401a801b124a2eac41f877f1c520504712818b0c2a00cc25686250b9a241c0098d5a806b00c400e80171f36001c081401d806201645d58003099e38e40a18073196a00e440180650cf6000401a8ed100ae007201cc92112222eac49280311c7201cc48782d100da2312018c00d166a00e4011800d00e625ec5aa8b570cce012c5ac85e3007a2d3c0248613095a00340088009009a0adc0188c01007d012e0068b5516ae199c256807312f611ac00880491d8a2c8404385e500a22d3c0268067013600fe5a5806f169100e60068b5500ba00345aa8157000602bc5f74033859e0b5c599402b82da25e4014c01b122100360388073001a05c44c4400d80e200cc0068073005205c44bc898d1d8a0c5c4bb8973009a00ac4c54033801a0c2c01c802300e6012c012817100e62634002c00508dd003633a800d004a00e401180731c4600cc256803e805301cc014404b8092231201cc675014d00360b8800d00e601c2006c00d0cea25e415f8e4b0add00361858011050a01c40a1807300c6045446289bb1d8a0dc44a48e33007226340528981009625cc2f181d9130625fc0068ed080e305bc011404982e2244a00ac01101ce019400a807100922442038c0fb0321012e039817113020224026400585f60012022c2af16ae2c8425489131d922bd401d82ac807f05c40398977058a00ee3bf8e29177e15fc026403382e2262a002c8a11fca01d4002402982e22312011c0170052010c011803313c2000c4f589f113de01c401d8d6b13e500ee25685e31c320c34763402993e200944ef80230066043401f800313d612b400888d9005227a4230804d00ce279402587351c5209bc71e4033802e2784001803313d5005e01d801713e100fe4f88003015227aa011c00313d6008c4ac803f02e2278201fc9f10046005e001801700d1008e00189eb2012008c01dc01b11b1008e001801117de00fc011803a807f2784022800313d627a4026807713e600ec4f8804302923b44074803f13ce0f742b989ee807f02e401f407793e201144ee82c50c221dfc714859500f22792022c00313d601644f0802513e2277c256866f02e2256402289e500ee012e00180590022012c4f4802317dd012e02c89e1097e000c4f589f10cde31c41e8804b1d96279c1ee804c80f312fc00189eb0cde12b41628e2d0efe1e142e68dcb1c521cec85e8bbf13d215ec2308c7107a20ccc1d686e502a901161c7803b800627ac4f284ab007601644f0802513e2277c337817112b2011403bc7351c5238f4038c5cd217a09ba022c00313d601644f089f10cde004405189e3087227a406f804c807701944f2803b13c2277400189eb13de19d412c89f1008601141368149203e27a200bc0710036000c4f5801713dd01c600189eb003601c44f9800713dd01c600189eb003625642368059055e277c0268065003202e44f3401789a20abc4ef8069000e27cc4ac8667002e277403c806d84fe356a00bc23d06360c7c00b404580060114333806900da3a9a022cb5713e219d41be4007800e0114038806d82e20582003c62d0006001c034404592f605b44f04005816e001201ac035046a01641578076806b12fc01a8059047a035403683ad075614941c38e04806b05f403e8371006a011477e407d829a29fa03dc00304ee2d4201fc1eb007d015e0f5805680b30acc02c407783d6061203ac1eb044d01b60f58dea80ab07ac0f4404b84020162023c22f00b1010e0f582b4808308e402c400583ae001201fc4bf05d20fac1c2803f0ad2010a01fc4bf05d20fac44e825d025900ee2c189f0805f43c45ca8b2b016a2e3c5c28b3f1c4215fc25881a6802b0044017400780ca00540034009801204d201ac0091bf900be00480ac805300246164023801229ba006c0092155001e01180030036001c12a82af001a19444c2827f010a00a40cb8d5a805300240088003015a2e12006c0031725))) (q (q (ReplayFast.packedGroup 3 0x2d440398b930086388c764807b15fe01840028b9480030c7c0038003055e2cfc000800913d6002c169823515fd002e02c8003000e2e4c026857f0626016c00f8d80801300040038003055e2cfc189805b00b208d471c806b15fe1ae4595400180b20abc0038003167e0c4c000898500b62e4c0348e3900d636e4595844908b61ae400a8aff005e0a1c325400180b6000c0038059172601342bf831f0012356c139800106263602004c31f000e000c03989eb055e2cfc167800b00a62caa003c007055e001c006800f0046388c5ab8b21004a12b400482b705f62d6417c803b1e710026003800f00460034039897b0092) (ReplayFast.packedGroup 2 0x10414b81ad03e234943208d228017001c001800116a200140128b3f00e6050c00681771656002457f82bb00f60c3c0268b930dd638a464c8b6f005a2dec2cd86e90d9a0294109800a801b000c003800116a2002457f8005172601340398985172a0184140800b8082298a004c047000b013400180070002)) (q (ReplayFast.packedGroup 1 0xc003891d00b6000c003800116a226ec0398143009a00140128b3f1726002457f82bb001a05dc03d830f0dd638a464c8b6f005a2dec2cd800b1a56) (ReplayFast.packedGroup 0 0x1c0018b91000e000c00289eb00022d447368b92800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23296 : (runProg 6 (evenMask 217) (s23296,get4 s23296 0) p23296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h70 h78 h88 h90 h94 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23296 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4358 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u94 (R u88 Z1136 88) 94),Z5253,(R u94 (R u88 Z1136 88) 94),(R u94 (R u88 Z1136 88) 94)⟩,⟨(R Z2100 u120 120),(R Z5803 u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3070⟩,⟨⟨Z187,(R Z4606 u120 120),Z187,Z187⟩,⟨Z1430,(R Z5404 u120 120),Z1430,Z1430⟩,⟨(R u45 Z2299 45),Z6677,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R u43 Z519 43),(R (R Z4810 u8 8) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1617,(R (R (R Z5517 u26 26) u90 90) u120 120),Z1617,Z1617⟩,⟨(R u113 Z2519 113),Z7422,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3653⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4984 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1890,Z1890⟩,⟨Z2750,Z7814,Z2750,Z2750⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4422 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1183 88),Z5277,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2177,(R Z5854 u124 124),Z2177,Z2177⟩,Z3179⟩,⟨⟨(R Z272 u14 14),(R Z4664 u124 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1466,(R (R Z5438 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u109 Z2326 109),Z6862,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3433⟩,⟨⟨Z579,(R (R (R (R Z4835 u8 8) u26 26) u90 90) u124 124),Z579,Z579⟩,⟨(R u88 Z1669 88),(R (R Z5588 u26 26) u90 90),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2553 113),Z7527,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3715⟩,⟨⟨Z960,(R Z5038 u120 120),Z960,Z960⟩,⟨Z1967,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1967,Z1967⟩,⟨Z2833,Z7843,Z2833,Z2833⟩,(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u88 Z1250 88) u120 120),(R Z5301 u126 126),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨(R u107 Z2226 107),(R Z6050 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3246⟩,⟨⟨Z344,(R Z4732 u126 126),Z344,Z344⟩,⟨Z1577,Z5473,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6991 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3498⟩,⟨⟨(R u45 Z634 45),(R Z4875 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1778,(R (R (R Z5604 u26 26) u90 90) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2613 113),Z7611,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3794⟩,⟨⟨Z1004,(R (R Z5209 u26 26) u90 90),Z1004,Z1004⟩,⟨Z2029,Z5711,Z2029,Z2029⟩,(R Z2866 u24 24),Z4100⟩⟩,⟨⟨⟨Z161,Z4536,Z161,Z161⟩,⟨Z1393,(R (R Z5346 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u43 Z2243 43),Z6418,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3273⟩,⟨⟨(R u1 Z423 1),(R (R Z4780 u8 8) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1601,(R Z5501 u126 126),Z1601,Z1601⟩,⟨(R u49 Z2490 49),Z7150,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3591⟩,⟨⟨(R Z772 u80 80),(R Z4935 u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1862,(R (R Z5620 u26 26) u90 90),Z1862,Z1862⟩,⟨(R (R Z2680 u120 120) u124 124),Z7752,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3861⟩,⟨⟨Z1065,(R (R Z5237 u26 26) u90 90),Z1065,Z1065⟩,⟨Z2061,(R Z5758 u124 124),Z2061,Z2061⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z4248 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4372 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,Z5258,Z1161,Z1161⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5812 u120 120) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3075⟩,⟨⟨(R u1 Z195 1),Z4620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1434 u26 26),(R (R Z5412 u120 120) u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2312 45),Z6695,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3337⟩,⟨⟨(R u107 Z545 107),(R (R Z4822 u8 8) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1623,Z5521,Z1623,Z1623⟩,⟨(R u49 Z2523 49),Z7449,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩,⟨⟨(R Z907 u26 26),(R (R (R Z4988 u26 26) u90 90) u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u109 Z1925 109),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7824,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z35,(R (R Z4430 u26 26) u90 90),Z35,Z35⟩,⟨Z1193,(R Z5282 u124 124),Z1193,Z1193⟩,⟨Z2202,(R (R Z5860 u124 124) u126 126),Z2202,Z2202⟩,(R Z3183 u30 30)⟩,⟨⟨Z318,(R Z4684 u124 124),Z318,Z318⟩,⟨(R u94 Z1500 94),(R (R Z5442 u26 26) u90 90),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 Z2330 45),Z6879,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3439⟩,⟨⟨Z589,(R Z4850 u8 8),Z589,Z589⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5592 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),Z7545,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3733⟩,⟨⟨Z979,(R Z5043 u120 120),Z979,Z979⟩,⟨Z1990,(R Z5660 u124 124),Z1990,Z1990⟩,⟨(R Z2837 u120 120),Z7848,(R Z2837 u120 120),(R Z2837 u120 120)⟩,(R (R Z4042 u8 8) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4466 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1275 u26 26),(R (R Z5308 u120 120) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2230 107),(R Z6098 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3261⟩,⟨⟨Z349,(R Z4740 u8 8),Z349,Z349⟩,⟨Z1581,(R Z5478 u124 124),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7000 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3519⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4890 u8 8) u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1782,(R (R Z5608 u26 26) u90 90),Z1782,Z1782⟩,⟨Z2645,Z7628,Z2645,Z2645⟩,Z3823⟩,⟨⟨(R u88 Z1020 88),Z5215,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2043,(R Z5722 u124 124),Z2043,Z2043⟩,(R u113 Z2934 113),Z4120⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4556,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1408,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1408,Z1408⟩,⟨(R u43 Z2247 43),Z6434,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3277⟩,⟨⟨Z459,(R (R (R Z4786 u8 8) u26 26) u90 90),Z459,Z459⟩,⟨Z1605,(R Z5505 u120 120),Z1605,Z1605⟩,⟨(R u113 Z2507 113),Z7172,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩,⟨⟨Z776,Z4955,Z776,Z776⟩,⟨Z1870,(R (R Z5624 u26 26) u90 90),Z1870,Z1870⟩,⟨(R u113 Z2712 113),Z7760,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3866⟩,⟨⟨Z1093,(R (R Z5241 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2077,(R Z5775 u120 120),Z2077,Z2077⟩,(R u107 Z3037 107),Z4279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4396,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1172 u24 24),(R Z5265 u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5835 u124 124) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z232 65),Z4632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1445,(R Z5428 u124 124),Z1445,Z1445⟩,⟨(R u109 Z2316 109),Z6792,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3355⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4827 u8 8) u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u94 Z1652 94),(R Z5540 u126 126),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u49 Z2529 49),Z7467,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3680⟩,⟨⟨Z932,(R Z5009 u124 124),Z932,Z932⟩,⟨Z1944,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1944,Z1944⟩,⟨Z2787,Z7829,Z2787,Z2787⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4442 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1232 88),Z5286,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u43 Z2210 43),(R Z5867 u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3234⟩,⟨⟨Z331,(R Z4700 u124 124),Z331,Z331⟩,⟨(R u94 (R u78 Z1553 78) 94),(R Z5452 u126 126),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,⟨(R u45 Z2335 45),(R Z6936 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3464⟩,⟨⟨Z607,(R (R Z4857 u8 8) u126 126),Z607,Z607⟩,⟨Z1755,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z7587,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩,⟨⟨Z985,(R Z5048 u124 124),Z985,Z985⟩,⟨(R Z1994 u70 70),(R Z5690 u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2842,Z7852,Z2842,Z2842⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4496,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1304 u90 90),(R Z5312 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2235 107),Z6298,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3265⟩,⟨⟨(R u88 Z385 88),(R (R Z4748 u8 8) u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1585,(R Z5485 u124 124),Z1585,Z1585⟩,⟨Z2435,(R Z7032 u70 70),Z2435,Z2435⟩,Z3553⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (R (R Z4899 u8 8) u120 120) u126 126),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1833,(R (R Z5612 u26 26) u90 90),Z1833,Z1833⟩,⟨Z2650,Z7693,Z2650,Z2650⟩,Z3829⟩,⟨⟨(R u88 Z1027 88),(R Z5220 u126 126),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2049,(R Z5740 u124 124),Z2049,Z2049⟩,(R Z2968 u26 26),Z4216⟩⟩,⟨⟨⟨Z175,(R Z4576 u120 120),Z175,Z175⟩,⟨Z1412,(R Z5369 u120 120),Z1412,Z1412⟩,⟨(R u43 Z2251 43),Z6448,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3281⟩,⟨⟨Z489,(R Z4792 u8 8),Z489,Z489⟩,⟨Z1609,(R (R Z5509 u26 26) u90 90),Z1609,Z1609⟩,⟨(R u113 Z2511 113),Z7256,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨(R u16 Z796 16),(R Z4964 u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1877,(R (R (R Z5628 u26 26) u90 90) u120 120),Z1877,Z1877⟩,⟨(R u113 Z2719 113),Z7765,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩,⟨⟨Z1105,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1105,Z1105⟩,⟨Z2084,Z5782,Z2084,Z2084⟩,(R Z3047 u124 124),(R Z4308 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4412 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1179 88),Z5271,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2171,Z5842,Z2171,Z2171⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z244 u70 70),Z4648,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5434 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2322 109),Z6844,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩,⟨⟨Z565,(R (R (R Z4831 u8 8) u26 26) u90 90),Z565,Z565⟩,⟨(R u88 Z1660 88),(R Z5574 u124 124),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2549 113),Z7485,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3708⟩,⟨⟨Z941,(R Z5026 u124 124),Z941,Z941⟩,⟨Z1955,(R (R (R (R Z5648 u26 26) u90 90) u120 120) u126 126),Z1955,Z1955⟩,⟨Z2796,Z7836,Z2796,Z2796⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4450 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1239 88),(R Z5295 u124 124),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u43 Z2217 43),(R (R Z5871 u120 120) u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3238⟩,⟨⟨Z336,(R (R Z4716 u120 120) u126 126),Z336,Z336⟩,⟨Z1573,Z5459,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6961 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3491⟩,⟨⟨Z615,(R Z4867 u8 8),Z615,Z615⟩,⟨Z1771,(R (R Z5600 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2602 113),Z7595,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3761⟩,⟨⟨Z992,Z5199,Z992,Z992⟩,⟨Z2020,Z5701,Z2020,Z2020⟩,Z2852,Z4076⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4516,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1362,(R (R Z5341 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u107 Z2239 107),Z6348,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3269⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (R Z4771 u8 8) u26 26) u90 90),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1589,(R Z5495 u120 120),Z1589,Z1589⟩,⟨(R Z2483 u80 80),Z7094,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3581⟩,⟨⟨(R u16 Z730 16),(R (R Z4924 u26 26) u90 90),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1853,(R (R Z5616 u26 26) u90 90),Z1853,Z1853⟩,⟨(R (R Z2676 u120 120) u124 124),Z7746,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3854⟩,⟨⟨(R u88 Z1034 88),Z5224,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2054,(R Z5749 u120 120),Z2054,Z2054⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),Z4236⟩⟩,⟨⟨⟨Z182,Z4592,Z182,Z182⟩,⟨Z1420,Z5383,Z1420,Z1420⟩,⟨(R u107 Z2272 107),Z6613,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3300⟩,⟨⟨Z500,(R Z4804 u8 8),Z500,Z500⟩,⟨Z1613,(R (R Z5513 u26 26) u90 90),Z1613,Z1613⟩,⟨(R u113 Z2515 113),Z7410,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4980 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1886,(R (R Z5632 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2731,Z7808,Z2731,Z2731⟩,Z3879⟩,⟨⟨(R u88 Z1125 88),Z5249,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2093,(R (R Z5786 u124 124) u126 126),Z2093,Z2093⟩,Z3063,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4364 u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 Z1139 94),(R Z5254 u120 120),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R Z2101 u120 120),(R Z5804 u124 124),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3071⟩,⟨⟨Z189,(R Z4608 u120 120),Z189,Z189⟩,⟨Z1431,(R Z5408 u120 120),Z1431,Z1431⟩,⟨(R u45 Z2300 45),Z6681,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3318⟩,⟨⟨(R u43 Z522 43),(R (R Z4811 u8 8) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1618,(R (R (R Z5518 u26 26) u90 90) u124 124),Z1618,Z1618⟩,⟨(R u113 Z2520 113),Z7440,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4985 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),(R (R Z5637 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2754,Z7817,Z2754,Z2754⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4424 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1184 88),Z5278,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2178,(R (R Z5857 u120 120) u124 124),Z2178,Z2178⟩,(R Z3180 u30 30)⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4668 u126 126),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1477,(R (R (R Z5439 u26 26) u90 90) u120 120),Z1477,Z1477⟩,⟨(R u109 Z2327 109),Z6869,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3434⟩,⟨⟨(R u16 Z582 16),(R (R (R (R Z4836 u8 8) u26 26) u90 90) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5589 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2554 113),Z7528,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩,⟨⟨Z967,(R Z5039 u124 124),Z967,Z967⟩,⟨Z1975,Z5655,Z1975,Z1975⟩,⟨(R Z2834 u120 120),Z7844,(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u88 Z1251 88) u120 120),Z5302,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u107 Z2227 107),(R Z6070 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3250⟩,⟨⟨Z346,(R Z4734 u8 8),Z346,Z346⟩,⟨Z1578,Z5474,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6996 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3500⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4881 u8 8) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1779,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1779,Z1779⟩,⟨(R u113 Z2614 113),Z7617,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3799⟩,⟨⟨Z1005,Z5211,Z1005,Z1005⟩,⟨Z2032,(R Z5713 u120 120),Z2032,Z2032⟩,(R u49 Z2902 49),(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4540 u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1398,(R (R Z5347 u26 26) u90 90),Z1398,Z1398⟩,⟨(R u43 Z2244 43),Z6422,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3274⟩,⟨⟨(R u65 Z437 65),(R (R Z4781 u8 8) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1602,Z5502,Z1602,Z1602⟩,⟨(R u49 Z2496 49),Z7163,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3595⟩,⟨⟨(R Z773 u80 80),(R (R Z4939 u26 26) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1863,(R (R (R Z5621 u26 26) u90 90) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2688 49),Z7753,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3862⟩,⟨⟨Z1089,(R (R Z5238 u26 26) u90 90),Z1089,Z1089⟩,⟨Z2063,(R Z5765 u124 124),Z2063,Z2063⟩,(R u43 Z3005 43),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4384,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1165,Z5260,Z1165,Z1165⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5814 u124 124) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3077⟩,⟨⟨(R u1 Z200 1),Z4624,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1437 u26 26),(R (R Z5413 u120 120) u126 126),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2313 109),Z6697,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3339⟩,⟨⟨(R u107 Z547 107),(R (R Z4823 u8 8) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1625,Z5523,Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z7451,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3674⟩,⟨⟨(R Z908 u26 26),(R (R (R Z4989 u26 26) u90 90) u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u109 Z1931 109),(R (R (R Z5641 u26 26) u90 90) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7825,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4432 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1228 88),(R Z5283 u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2203,(R Z5861 u124 124),Z2203,Z2203⟩,(R Z3184 u30 30)⟩,⟨⟨Z320,(R Z4688 u126 126),Z320,Z320⟩,⟨(R u94 Z1501 94),Z5443,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2331 45),Z6880,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3460⟩,⟨⟨Z593,(R Z4854 u8 8),Z593,Z593⟩,⟨Z1731,(R (R Z5593 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2558 113),Z7552,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3735⟩,⟨⟨Z982,(R Z5044 u124 124),Z982,Z982⟩,⟨(R Z1991 u70 70),Z5673,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2838 u120 120),Z7849,(R Z2838 u120 120),(R Z2838 u120 120)⟩,(R (R Z4044 u8 8) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4468 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1276 u26 26),(R Z5309 u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2232 107),(R Z6100 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3262⟩,⟨⟨Z350,(R Z4742 u8 8),Z350,Z350⟩,⟨Z1582,(R Z5479 u126 126),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7012 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3521⟩,⟨⟨(R u109 Z657 109),(R (R Z4892 u8 8) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1789 43),(R (R Z5609 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2646,Z7629,Z2646,Z2646⟩,Z3826⟩,⟨⟨(R u88 Z1021 88),Z5216,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2044,Z5726,Z2044,Z2044⟩,(R u113 Z2937 113),Z4200⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4560,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1409,(R (R Z5351 u26 26) u90 90),Z1409,Z1409⟩,⟨(R u43 Z2248 43),Z6438,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3278⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4788 u8 8),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1606,(R (R Z5506 u124 124) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z7201,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩,⟨⟨(R u16 Z783 16),Z4957,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1873,(R (R Z5625 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2713 113),Z7761,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩,⟨⟨Z1095,(R (R Z5242 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2079,(R Z5776 u124 124),Z2079,Z2079⟩,(R u107 Z3042 107),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1173 u24 24),Z5267,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5839 u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z233 65),(R Z4636 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1447,(R (R Z5431 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u109 Z2317 109),Z6805,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4828 u8 8) u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 (R u88 Z1653 88) 94),(R Z5548 u124 124),(R u94 (R u88 Z1653 88) 94),(R u94 (R u88 Z1653 88) 94)⟩,⟨(R u49 Z2530 49),Z7474,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3684⟩,⟨⟨(R Z933 u90 90),(R Z5018 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1947,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1947,Z1947⟩,⟨Z2790,Z7832,Z2790,Z2790⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4444 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1233 88),(R Z5288 u120 120),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u43 Z2212 43),(R Z5868 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3235⟩,⟨⟨Z332,(R Z4704 u126 126),Z332,Z332⟩,⟨(R u94 (R u78 Z1559 78) 94),Z5455,(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,⟨(R u45 Z2337 45),(R Z6938 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3470⟩,⟨⟨(R Z612 u80 80),(R (R Z4864 u8 8) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1756,(R (R Z5597 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z7589,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3758⟩,⟨⟨Z988,(R (R Z5052 u120 120) u126 126),Z988,Z988⟩,⟨(R Z1995 u70 70),(R Z5694 u120 120),(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2845,Z4068⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4498 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1305 u90 90),(R (R Z5314 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2236 107),Z6320,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3266⟩,⟨⟨Z386,(R (R Z4749 u8 8) u126 126),Z386,Z386⟩,⟨Z1586,(R Z5486 u126 126),Z1586,Z1586⟩,⟨Z2456,(R Z7033 u70 70),Z2456,Z2456⟩,Z3572⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R (R (R Z4901 u8 8) u124 124) u126 126),(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z1837,(R (R (R Z5613 u26 26) u90 90) u120 120),Z1837,Z1837⟩,⟨Z2651,Z7725,Z2651,Z2651⟩,Z3830⟩,⟨⟨(R u88 Z1028 88),Z5221,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2050,(R Z5741 u126 126),Z2050,Z2050⟩,(R Z2970 u26 26),Z4220⟩⟩,⟨⟨⟨Z176,(R Z4580 u124 124),Z176,Z176⟩,⟨Z1413,(R Z5370 u124 124),Z1413,Z1413⟩,⟨(R u43 Z2252 43),Z6537,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3282⟩,⟨⟨(R u78 Z492 78),(R (R Z4795 u8 8) u120 120),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1610,(R (R Z5510 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u113 Z2512 113),Z7285,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R Z4966 u26 26) u90 90),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1879,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1879,Z1879⟩,⟨(R u113 Z2720 113),Z7767,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3876⟩,⟨⟨Z1114,(R (R Z5246 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2086,(R (R Z5783 u120 120) u124 124),Z2086,Z2086⟩,Z3053,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4414 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1180 88),(R Z5273 u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2174,(R (R Z5847 u120 120) u124 124),Z2174,Z2174⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4652,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5435 u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 Z2323 109),Z6846,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3378⟩,⟨⟨(R u16 Z570 16),(R (R (R Z4832 u8 8) u26 26) u90 90),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u94 (R u88 Z1662 88) 94),Z5576,(R u94 (R u88 Z1662 88) 94),(R u94 (R u88 Z1662 88) 94)⟩,⟨(R u113 Z2550 113),Z7488,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3710⟩,⟨⟨Z957,(R Z5027 u126 126),Z957,Z957⟩,⟨Z1961,(R (R (R Z5649 u26 26) u90 90) u120 120),Z1961,Z1961⟩,⟨Z2797,Z7838,Z2797,Z2797⟩,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4452 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1241 88),(R Z5296 u126 126),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u43 Z2222 43),(R (R Z5872 u124 124) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3239⟩,⟨⟨Z340,(R Z4720 u120 120),Z340,Z340⟩,⟨Z1574,(R Z5460 u120 120),Z1574,Z1574⟩,⟨(R u109 Z2360 109),(R Z6963 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3493⟩,⟨⟨(R Z616 u80 80),(R (R Z4872 u8 8) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1772,(R (R Z5601 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2603 113),Z7596,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3762⟩,⟨⟨Z997,(R Z5204 u120 120),Z997,Z997⟩,⟨Z2021,(R Z5704 u120 120),Z2021,Z2021⟩,Z2861,Z4080⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4520,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1365,(R (R Z5343 u26 26) u90 90),Z1365,Z1365⟩,⟨(R u107 Z2240 107),Z6350,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3270⟩,⟨⟨Z406,(R Z4773 u8 8),Z406,Z406⟩,⟨Z1590,(R Z5496 u124 124),Z1590,Z1590⟩,⟨(R Z2484 u80 80),Z7133,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3582⟩,⟨⟨(R u16 Z732 16),Z4927,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1856,(R (R Z5617 u26 26) u90 90),Z1856,Z1856⟩,⟨(R Z2677 u120 120),Z7747,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3858⟩,⟨⟨Z1039,Z5226,Z1039,Z1039⟩,⟨Z2055,(R (R Z5750 u124 124) u126 126),Z2055,Z2055⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z4240 u120 120)⟩⟩,⟨⟨⟨Z184,Z4596,Z184,Z184⟩,⟨Z1421,Z5384,Z1421,Z1421⟩,⟨(R u107 Z2273 107),Z6616,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨(R u78 Z503 78),(R Z4805 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1614,(R (R Z5514 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u113 Z2516 113),Z7412,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4981 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1887,(R (R Z5633 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2734,Z7810,Z2734,Z2734⟩,Z3880⟩,⟨⟨Z1128,Z5250,Z1128,Z1128⟩,⟨(R Z2096 u120 120),(R Z5787 u124 124),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3065,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4366,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1148,(R Z5256 u126 126),Z1148,Z1148⟩,⟨Z2102,(R Z5805 u126 126),Z2102,Z2102⟩,Z3073⟩,⟨⟨Z190,(R Z4612 u124 124),Z190,Z190⟩,⟨Z1432,(R Z5409 u124 124),Z1432,Z1432⟩,⟨(R u45 Z2309 45),Z6693,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3322⟩,⟨⟨(R u43 Z531 43),(R Z4812 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1619,(R (R (R Z5519 u26 26) u90 90) u126 126),Z1619,Z1619⟩,⟨(R u113 Z2521 113),Z7443,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3656⟩,⟨⟨(R Z904 u26 26),(R (R Z4986 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u109 Z1918 109),(R (R Z5638 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2757,Z7818,Z2757,Z2757⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4426 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1187,Z5279,Z1187,Z1187⟩,⟨Z2197,(R (R Z5858 u120 120) u126 126),Z2197,Z2197⟩,(R Z3181 u30 30)⟩,⟨⟨Z300,Z4676,Z300,Z300⟩,⟨(R Z1490 u30 30),(R (R (R Z5440 u26 26) u90 90) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2328 109),Z6874,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3436⟩,⟨⟨(R u16 Z583 16),(R (R (R Z4837 u8 8) u26 26) u90 90),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5590 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),Z7530,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3719⟩,⟨⟨Z970,(R Z5040 u126 126),Z970,Z970⟩,⟨Z1981,Z5658,Z1981,Z1981⟩,⟨(R Z2835 u120 120),Z7845,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4036 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u88 Z1252 88) u120 120),Z5306,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨(R u107 Z2228 107),(R Z6072 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3258⟩,⟨⟨Z347,(R (R (R Z4738 u8 8) u26 26) u90 90),Z347,Z347⟩,⟨Z1579,Z5475,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6997 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3501⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4885 u8 8) u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1780,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1780,Z1780⟩,⟨Z2628,Z7625,Z2628,Z2628⟩,Z3800⟩,⟨⟨Z1009,Z5213,Z1009,Z1009⟩,⟨Z2038,(R Z5714 u124 124),Z2038,Z2038⟩,(R u113 Z2921 113),(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4544 u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1399,(R (R (R Z5348 u26 26) u90 90) u120 120),Z1399,Z1399⟩,⟨(R u43 Z2245 43),Z6426,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3275⟩,⟨⟨(R u65 Z440 65),(R (R Z4782 u8 8) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1603,(R (R Z5503 u120 120) u124 124),Z1603,Z1603⟩,⟨(R u49 Z2505 49),Z7165,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3596⟩,⟨⟨(R Z774 u80 80),Z4946,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1866,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1866,Z1866⟩,⟨(R u49 Z2694 49),Z7757,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3863⟩,⟨⟨Z1090,(R (R Z5239 u26 26) u90 90),Z1090,Z1090⟩,⟨Z2066,(R Z5770 u120 120),Z2066,Z2066⟩,(R u43 Z3009 43),(R (R Z4264 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4388,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z5263,Z1167,Z1167⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5832 u120 120) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3078⟩,⟨⟨(R u1 Z206 1),Z4626,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1439 u26 26),(R (R Z5415 u124 124) u126 126),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2314 109),Z6702,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨(R u107 Z548 107),(R (R Z4824 u8 8) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u16 Z1631 16),(R Z5529 u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2525 49),Z7452,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3675⟩,⟨⟨(R Z930 u90 90),(R (R Z4990 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1939,(R (R Z5642 u26 26) u90 90),Z1939,Z1939⟩,⟨(R Z2785 u126 126),Z7827,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z3985 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4434 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1229 88),Z5284,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2204,(R (R Z5863 u120 120) u124 124),Z2204,Z2204⟩,Z3211⟩,⟨⟨Z328,Z4692,Z328,Z328⟩,⟨Z1518,Z5445,Z1518,Z1518⟩,⟨(R u45 Z2332 45),(R Z6916 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3462⟩,⟨⟨Z594,(R (R Z4855 u8 8) u120 120),Z594,Z594⟩,⟨Z1742,(R (R (R Z5594 u26 26) u90 90) u120 120),Z1742,Z1742⟩,⟨Z2575,Z7560,Z2575,Z2575⟩,Z3737⟩,⟨⟨Z983,(R Z5045 u126 126),Z983,Z983⟩,⟨(R Z1992 u70 70),(R Z5676 u120 120),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2839,Z7850,Z2839,Z2839⟩,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1278 u26 26),(R (R Z5310 u124 124) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2233 107),Z6118,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3263⟩,⟨⟨Z351,(R Z4743 u8 8),Z351,Z351⟩,⟨Z1583,Z5480,Z1583,Z1583⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7029 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3536⟩,⟨⟨(R u109 Z659 109),(R Z4897 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1815 107),(R (R Z5610 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,Z7631,Z2647,Z2647⟩,Z3827⟩,⟨⟨(R u88 Z1022 88),(R Z5218 u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2046,(R Z5735 u124 124),Z2046,Z2046⟩,Z2946,(R (R Z4202 u26 26) u90 90)⟩⟩,⟨⟨⟨Z172,Z4568,Z172,Z172⟩,⟨Z1410,Z5354,Z1410,Z1410⟩,⟨(R u43 Z2249 43),Z6442,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3279⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4789 u8 8),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1607,(R Z5507 u124 124),Z1607,Z1607⟩,⟨(R u113 Z2509 113),Z7226,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3616⟩,⟨⟨(R u16 Z784 16),(R Z4962 u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1875,(R (R Z5626 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2714 113),Z7762,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩,⟨⟨Z1101,(R (R (R Z5243 u26 26) u90 90) u120 120),Z1101,Z1101⟩,⟨Z2080,(R Z5779 u120 120),Z2080,Z2080⟩,(R u107 Z3044 107),(R Z4300 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4404,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1177 88),Z5268,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2155,(R Z5840 u124 124),Z2155,Z2155⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z237 65),(R Z4640 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1456,(R (R Z5432 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u109 Z2319 109),Z6817,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3372⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4829 u8 8) u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u94 Z1655 94),Z5566,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u49 Z2531 49),Z7481,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3686⟩,⟨⟨(R Z934 u90 90),Z5023,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1949,(R (R Z5646 u26 26) u90 90),Z1949,Z1949⟩,⟨Z2793,Z7833,Z2793,Z2793⟩,(R (R (R Z3998 u8 8) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4446 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1235 88),(R Z5289 u124 124),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u43 Z2213 43),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3236⟩,⟨⟨Z334,Z4708,Z334,Z334⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),Z5456,(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,⟨(R u109 Z2356 109),(R Z6945 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨(R Z613 u80 80),(R (R Z4865 u8 8) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1768,(R (R Z5598 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u49 Z2590 49),Z7592,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3759⟩,⟨⟨Z989,(R (R Z5054 u124 124) u126 126),Z989,Z989⟩,⟨Z2017,(R Z5695 u124 124),Z2017,Z2017⟩,Z2846,(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4500 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,(R Z5324 u124 124),Z1360,Z1360⟩,⟨(R u107 Z2237 107),Z6342,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3267⟩,⟨⟨(R u88 Z389 88),(R Z4750 u8 8),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1587,(R Z5491 u124 124),Z1587,Z1587⟩,⟨Z2478,(R Z7036 u70 70),Z2478,Z2478⟩,Z3575⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4902 u8 8) u124 124),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1849,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1849,Z1849⟩,⟨Z2652,Z7729,Z2652,Z2652⟩,Z3831⟩,⟨⟨(R u88 Z1032 88),(R (R Z5222 u26 26) u90 90),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2051,Z5746,Z2051,Z2051⟩,(R Z2971 u26 26),Z4224⟩⟩,⟨⟨⟨Z178,(R Z4584 u126 126),Z178,Z178⟩,⟨Z1418,Z5373,Z1418,Z1418⟩,⟨(R u107 Z2269 107),Z6549,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3283⟩,⟨⟨(R u78 Z496 78),(R (R (R Z4800 u8 8) u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1611,(R (R Z5511 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u113 Z2513 113),Z7288,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4977 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1884,(R (R (R Z5630 u26 26) u90 90) u126 126),Z1884,Z1884⟩,⟨(R u113 Z2725 113),Z7768,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3877⟩,⟨⟨(R u88 Z1122 88),Z5247,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2088,(R (R Z5784 u120 120) u126 126),Z2088,Z2088⟩,Z3056,(R (R Z4318 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4416 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1181 88),(R Z5274 u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2175,(R (R Z5848 u120 120) u126 126),Z2175,Z2175⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z270 u8 8),(R Z4658 u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5436 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2324 109),Z6847,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3417⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4833 u8 8) u26 26) u90 90),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u94 Z1664 94),(R (R Z5584 u124 124) u126 126),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u113 Z2551 113),Z7523,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3712⟩,⟨⟨Z958,(R Z5034 u126 126),Z958,Z958⟩,⟨Z1962,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1962,Z1962⟩,⟨Z2807,Z7839,Z2807,Z2807⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4454 u26 26) u90 90) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1244 88),(R Z5299 u120 120),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u43 Z2224 43),Z5903,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3241⟩,⟨⟨Z341,(R (R Z4724 u124 124) u126 126),Z341,Z341⟩,⟨Z1575,(R Z5461 u124 124),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6970 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3495⟩,⟨⟨(R Z617 u80 80),(R (R Z4873 u8 8) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1774,(R (R Z5602 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2604 113),Z7608,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3763⟩,⟨⟨Z998,(R Z5205 u124 124),Z998,Z998⟩,⟨Z2022,(R (R Z5705 u124 124) u126 126),Z2022,Z2022⟩,(R Z2864 u24 24),Z4088⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4524,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1385,(R (R Z5344 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u107 Z2241 107),Z6406,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3271⟩,⟨⟨(R u1 Z414 1),(R Z4775 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1591,(R Z5497 u126 126),Z1591,Z1591⟩,⟨(R Z2485 u80 80),Z7135,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3585⟩,⟨⟨Z750,(R Z4933 u120 120),Z750,Z750⟩,⟨Z1858,(R (R Z5618 u26 26) u90 90),Z1858,Z1858⟩,⟨(R Z2678 u124 124),Z7749,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3859⟩,⟨⟨Z1044,(R (R Z5235 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2057,Z5754,Z2057,Z2057⟩,(R (R Z2996 u90 90) u124 124),(R Z4244 u124 124)⟩⟩,⟨⟨⟨Z185,Z4600,Z185,Z185⟩,⟨Z1422,Z5385,Z1422,Z1422⟩,⟨(R u107 Z2275 107),Z6646,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨(R Z509 u90 90),(R Z4806 u8 8),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1615,(R (R Z5515 u26 26) u90 90),Z1615,Z1615⟩,⟨(R u113 Z2517 113),Z7413,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4982 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1888,(R (R (R Z5634 u26 26) u90 90) u120 120),Z1888,Z1888⟩,⟨Z2748,Z7811,Z2748,Z2748⟩,Z3881⟩,⟨⟨(R u94 Z1130 94),Z5251,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R Z2098 u120 120),(R Z5788 u126 126),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3067,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4370 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1160,Z5257,Z1160,Z1160⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5811 u120 120) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3074⟩,⟨⟨Z191,(R Z4616 u126 126),Z191,Z191⟩,⟨Z1433,(R Z5410 u126 126),Z1433,Z1433⟩,⟨(R u45 Z2310 45),Z6694,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3325⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4813 u8 8) u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1620,(R (R Z5520 u26 26) u90 90),Z1620,Z1620⟩,⟨Z2522,Z7448,Z2522,Z2522⟩,Z3671⟩,⟨⟨Z906,(R (R (R Z4987 u26 26) u90 90) u120 120),Z906,Z906⟩,⟨(R u109 Z1924 109),(R (R (R Z5639 u26 26) u90 90) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7823,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4428 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1190,(R Z5281 u120 120),Z1190,Z1190⟩,⟨Z2201,(R Z5859 u120 120),Z2201,Z2201⟩,(R Z3182 u30 30)⟩,⟨⟨Z315,(R Z4680 u120 120),Z315,Z315⟩,⟨(R u94 Z1493 94),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨Z2329,Z6877,Z2329,Z2329⟩,Z3437⟩,⟨⟨(R u16 Z584 16),(R (R Z4845 u8 8) u120 120),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5591 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),Z7544,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3722⟩,⟨⟨Z971,Z5042,Z971,Z971⟩,⟨Z1986,(R Z5659 u120 120),Z1986,Z1986⟩,⟨(R Z2836 u120 120),Z7846,(R Z2836 u120 120),(R Z2836 u120 120)⟩,(R (R Z4040 u8 8) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R Z5307 u120 120) u124 124),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨(R u107 Z2229 107),(R Z6094 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3260⟩,⟨⟨Z348,(R Z4739 u8 8),Z348,Z348⟩,⟨Z1580,(R Z5477 u120 120),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6999 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3517⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4887 u8 8) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1781,(R (R Z5607 u26 26) u90 90),Z1781,Z1781⟩,⟨Z2639,Z7626,Z2639,Z2639⟩,Z3813⟩,⟨⟨(R u88 Z1016 88),Z5214,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2041,(R Z5721 u120 120),Z2041,Z2041⟩,(R u113 Z2928 113),(R Z4116 u126 126)⟩⟩,⟨⟨⟨Z165,(R Z4548 u126 126),Z165,Z165⟩,⟨Z1407,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1407,Z1407⟩,⟨(R u43 Z2246 43),Z6430,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3276⟩,⟨⟨Z455,(R Z4783 u8 8),Z455,Z455⟩,⟨Z1604,(R (R Z5504 u120 120) u126 126),Z1604,Z1604⟩,⟨(R u113 Z2506 113),Z7169,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨(R Z775 u80 80),(R (R Z4953 u26 26) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1867,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z7759,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3864⟩,⟨⟨Z1091,(R (R Z5240 u26 26) u90 90),Z1091,Z1091⟩,⟨Z2076,(R Z5771 u124 124),Z2076,Z2076⟩,(R u43 Z3018 43),Z4277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4392,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1168,(R Z5264 u120 120),Z1168,Z1168⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5834 u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3105⟩,⟨⟨(R u65 Z231 65),Z4628,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1444,(R (R Z5418 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u109 Z2315 109),Z6760,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3352⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4826 u8 8) u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1647 u24 24) u30 30),(R Z5539 u124 124),(R (R Z1647 u24 24) u30 30),(R (R Z1647 u24 24) u30 30)⟩,⟨(R u49 Z2526 49),Z7464,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3677⟩,⟨⟨(R Z931 u90 90),(R Z5008 u120 120),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1943,(R (R (R Z5643 u26 26) u90 90) u120 120),Z1943,Z1943⟩,⟨(R (R Z2786 u120 120) u126 126),Z7828,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,(R Z3987 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4436 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1230 88),Z5285,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2206,(R Z5865 u120 120),Z2206,Z2206⟩,Z3232⟩,⟨⟨Z329,(R Z4696 u120 120),Z329,Z329⟩,⟨(R u94 (R u78 Z1548 78) 94),(R Z5451 u124 124),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨(R u45 Z2334 45),(R Z6935 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3463⟩,⟨⟨Z605,(R (R Z4856 u8 8) u124 124),Z605,Z605⟩,⟨Z1754,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1754,Z1754⟩,⟨(R u49 Z2576 49),Z7584,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3739⟩,⟨⟨Z984,Z5046,Z984,Z984⟩,⟨(R Z1993 u70 70),(R Z5689 u120 120),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2841,Z7851,Z2841,Z2841⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4480,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1301 u90 90),(R Z5311 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2234 107),Z6182,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3264⟩,⟨⟨Z352,(R (R Z4747 u8 8) u120 120),Z352,Z352⟩,⟨Z1584,(R Z5484 u120 120),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7030 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3540⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4898 u8 8) u120 120) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u107 Z1819 107),(R (R Z5611 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,Z7632,Z2648,Z2648⟩,Z3828⟩,⟨⟨(R u88 Z1026 88),(R Z5219 u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2048,(R Z5739 u120 120),Z2048,Z2048⟩,Z2958,(R (R Z4204 u26 26) u90 90)⟩⟩,⟨⟨⟨Z174,Z4572,Z174,Z174⟩,⟨Z1411,Z5364,Z1411,Z1411⟩,⟨(R u43 Z2250 43),Z6446,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3280⟩,⟨⟨(R u78 Z486 78),(R Z4790 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1608,(R Z5508 u126 126),Z1608,Z1608⟩,⟨(R u113 Z2510 113),Z7253,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3617⟩,⟨⟨(R u16 Z787 16),(R Z4963 u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1876,(R (R Z5627 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u113 Z2718 113),Z7764,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3874⟩,⟨⟨Z1102,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1102,Z1102⟩,⟨Z2082,(R Z5780 u124 124),Z2082,Z2082⟩,(R u107 Z3045 107),(R Z4304 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4408 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1178 88),Z5269,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2169,(R Z5841 u126 126),Z2169,Z2169⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z239 65),(R Z4644 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1460 u90 90),(R (R Z5433 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2321 109),Z6843,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4830 u8 8) u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u88 Z1656 88),(R Z5573 u120 120),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2532 49),Z7482,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3707⟩,⟨⟨Z936,(R Z5025 u120 120),Z936,Z936⟩,⟨Z1950,(R (R (R (R Z5647 u26 26) u90 90) u120 120) u124 124),Z1950,Z1950⟩,⟨Z2795,Z7834,Z2795,Z2795⟩,(R (R (R Z4000 u8 8) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4448 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1238 88),Z5291,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u43 Z2216 43),(R (R Z5870 u120 120) u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3237⟩,⟨⟨Z335,(R (R Z4712 u120 120) u124 124),Z335,Z335⟩,⟨Z1572,Z5457,Z1572,Z1572⟩,⟨(R u109 Z2357 109),(R Z6960 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3489⟩,⟨⟨(R Z614 u80 80),(R (R Z4866 u8 8) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1769,(R (R Z5599 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u49 Z2591 49),Z7593,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3760⟩,⟨⟨Z991,(R (R Z5195 u26 26) u90 90),Z991,Z991⟩,⟨Z2018,(R Z5698 u120 120),Z2018,Z2018⟩,Z2851,(R (R Z4072 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4512,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1361,(R (R Z5340 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u107 Z2238 107),Z6346,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3268⟩,⟨⟨(R u88 Z398 88),(R Z4768 u8 8),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1588,(R Z5492 u126 126),Z1588,Z1588⟩,⟨Z2482,Z7081,Z2482,Z2482⟩,Z3579⟩,⟨⟨Z724,(R (R Z4903 u8 8) u126 126),Z724,Z724⟩,⟨Z1850,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1850,Z1850⟩,⟨(R (R Z2675 u120 120) u124 124),Z7744,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3847⟩,⟨⟨(R u88 Z1033 88),Z5223,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2052,(R (R Z5747 u120 120) u124 124),Z2052,Z2052⟩,(R (R Z2993 u124 124) u126 126),Z4232⟩⟩,⟨⟨⟨Z181,Z4588,Z181,Z181⟩,⟨Z1419,(R Z5379 u124 124),Z1419,Z1419⟩,⟨(R u107 Z2270 107),Z6562,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3284⟩,⟨⟨(R u78 Z498 78),(R Z4802 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1612,(R (R Z5512 u26 26) u90 90),Z1612,Z1612⟩,⟨(R u113 Z2514 113),Z7289,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4979 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1885,(R (R Z5631 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u113 Z2726 113),Z7801,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3878⟩,⟨⟨(R u94 (R u88 Z1123 88) 94),Z5248,(R u94 (R u88 Z1123 88) 94),(R u94 (R u88 Z1123 88) 94)⟩,⟨Z2090,(R Z5785 u120 120),Z2090,Z2090⟩,Z3057,(R (R Z4320 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4420,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1182 88),(R Z5275 u126 126),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2176,(R (R Z5850 u124 124) u126 126),Z2176,Z2176⟩,Z3169⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4660 u120 120),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5437 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2325 109),Z6859,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3432⟩,⟨⟨(R u16 Z577 16),(R (R (R (R Z4834 u8 8) u26 26) u90 90) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u94 (R u88 Z1666 88) 94),(R (R Z5587 u26 26) u90 90),(R u94 (R u88 Z1666 88) 94),(R u94 (R u88 Z1666 88) 94)⟩,⟨(R u113 Z2552 113),Z7526,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3713⟩,⟨⟨Z959,Z5036,Z959,Z959⟩,⟨Z1964,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1964,Z1964⟩,⟨Z2831,Z7842,Z2831,Z2831⟩,(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4456 u26 26) u90 90) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z5300 u124 124),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u43 Z2225 43),Z5978,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3244⟩,⟨⟨Z343,(R Z4728 u124 124),Z343,Z343⟩,⟨Z1576,Z5463,Z1576,Z1576⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6988 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3496⟩,⟨⟨Z618,(R (R Z4874 u8 8) u126 126),Z618,Z618⟩,⟨Z1775,(R (R Z5603 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u113 Z2605 113),Z7610,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3773⟩,⟨⟨Z1003,(R Z5206 u126 126),Z1003,Z1003⟩,⟨Z2026,Z5708,Z2026,Z2026⟩,(R Z2865 u24 24),Z4092⟩⟩,⟨⟨⟨Z141,Z4532,Z141,Z141⟩,⟨Z1387,(R (R Z5345 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2242,Z6410,Z2242,Z2242⟩,Z3272⟩,⟨⟨(R u1 Z420 1),(R Z4777 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1592,(R Z5500 u124 124),Z1592,Z1592⟩,⟨(R Z2486 u80 80),Z7136,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3589⟩,⟨⟨Z764,(R Z4934 u124 124),Z764,Z764⟩,⟨Z1859,(R (R Z5619 u26 26) u90 90),Z1859,Z1859⟩,⟨(R (R Z2679 u120 120) u124 124),Z7750,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3860⟩,⟨⟨Z1064,(R (R Z5236 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2060,Z5755,Z2060,Z2060⟩,(R (R Z2997 u90 90) u126 126),(R Z4246 u126 126)⟩⟩,⟨⟨⟨Z186,Z4604,Z186,Z186⟩,⟨Z1423,(R Z5399 u120 120),Z1423,Z1423⟩,⟨(R u107 Z2277 107),Z6673,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z512,(R (R Z4809 u8 8) u120 120),Z512,Z512⟩,⟨Z1616,(R (R Z5516 u26 26) u90 90),Z1616,Z1616⟩,⟨(R u113 Z2518 113),Z7415,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4983 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1889,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1889,Z1889⟩,⟨Z2749,Z7813,Z2749,Z2749⟩,Z3882⟩,⟨⟨(R u94 (R u88 Z1132 88) 94),Z5252,(R u94 (R u88 Z1132 88) 94),(R u94 (R u88 Z1132 88) 94)⟩,⟨(R Z2099 u120 120),Z5802,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3068,(R Z4356 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23296 ok23296)
