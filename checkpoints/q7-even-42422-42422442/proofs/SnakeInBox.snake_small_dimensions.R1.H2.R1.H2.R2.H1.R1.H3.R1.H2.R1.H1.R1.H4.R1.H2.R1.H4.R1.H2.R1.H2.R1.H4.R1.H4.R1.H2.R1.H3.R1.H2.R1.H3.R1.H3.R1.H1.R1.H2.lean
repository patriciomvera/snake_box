import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s32975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 57349) (lf 57349)) (node (lf 352291) (lf 112160387203096) (lf 352291) (lf 352291)) (node (lf 33539064504365) (lf 136354475212896) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 801730900873592868) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268844169) (lf 900827138461597726) (lf 10268844169) (lf 10268844169)) (node (lf 783720904639398026) (lf 864785690750517292) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8412670172895966150788) (lf 882780301003620360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 855780690384879664) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398543) (lf 954873083104755784) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015240155279) (lf 927847081589604404) (lf 105015240155279) (lf 105015240155279)) (node (lf 130855844044942) (lf 6124985643284297842702) (lf 130855844044942) (lf 130855844044942)) (lf 8121098337)) (node (node (lf 1253401) (lf 7600959357463881646096) (lf 1253401) (lf 1253401)) (node (lf 12013813906) (lf 7822320312737077985344) (lf 12013813906) (lf 12013813906)) (node (lf 729159) (lf 936830091722719252) (lf 729159) (lf 729159)) (lf 3178801))) (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 783713200071098398) (lf 1368103) (lf 1368103)) (node (lf 34638307647519) (lf 666607515668217864) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638241477) (lf 1071946878650515492) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 918829992434565166) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 9150593961442522431532) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874249) (lf 6493920523659648335884) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856946257) (lf 7674674294856513683506) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97317584773263) (lf 1008922877850550356) (lf 97317584773263) (lf 97317584773263)) (node (lf 8781505959783715651726) (lf 14227767348) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388905489) (lf 8560054940210190172174) (lf 44535388905489) (lf 44535388905489)) (lf 3211529)) (node (node (lf 101715631349897) (lf 131951059927056) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339772796967) (lf 116561118134336) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 801734202898137130) (lf 6510288981) (lf 6510288981)) (lf 3277113))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 9150404802561591132190) (lf 11208532105) (lf 11208532105)) (node (lf 35738356228145) (lf 738665112927502344) (lf 35738356228145) (lf 35738356228145)) (node (lf 16577781927) (lf 792726996932493354) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204103) (lf 878307492667850806) (lf 17043571204103) (lf 17043571204103)) (node (lf 96768634470540) (lf 11677417518) (lf 96768634470540) (lf 96768634470540)) (node (lf 8560262138234951729288) (lf 7231862344203410636812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129454063665) (lf 1071957873766400056) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 8855121781696298680336) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 116560447045686) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353743) (lf 1044913185855340558) (lf 132506252353743) (lf 132506252353743)) (lf 3178773)) (node (node (lf 1302559) (lf 8855220865286147522584) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 116561655005256) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 855781796473192498) (lf 15101272217) (lf 15101272217)) (lf 3342661))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (node (lf 15637815433) (lf 8855355976573503766558) (lf 15637815433) (lf 15637815433)) (node (lf 106115221553312) (lf 7674647250169005228040) (lf 106115221553312) (lf 106115221553312)) (node (lf 16712016101) (lf 855777394937020458) (lf 16712016101) (lf 16712016101))) (node (node (lf 96217938911371) (lf 475171) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049810471) (lf 8855392014166615818286) (lf 61026049810471) (lf 61026049810471)) (node (lf 13960323212) (lf 792710504258076684) (lf 13960323212) (lf 13960323212)) (node (lf 2023543) (lf 1071971067906097212) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 95667175669776) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607917) (lf 927853678659469370) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906966672) (lf 747678906030800916) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227941)) (node (node (lf 15100813471) (lf 10201022488) (lf 15100813471) (lf 15100813471)) (node (lf 12416639129) (lf 131955086458956) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 6494019616045590200356) (lf 1843297) (lf 1843297)) (lf 3375445)))) (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 113259898847256) (lf 1400995) (lf 1400995)) (node (lf 1423171021246464044) (lf 720652915320127496) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1892547) (lf 8781478931584518651940) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 1080971123556745246) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95668988559498) (lf 8264961094718503436332) (lf 95668988559498) (lf 95668988559498)) (node (lf 15503794375) (lf 1044909887589253128) (lf 15503794375) (lf 15503794375)) (node (lf 132507192058063) (lf 96764271493168) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44533509398537) (lf 1117002671837872200) (lf 44533509398537) (lf 44533509398537)) (node (lf 96218744414351) (lf 918844280247222324) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523156041) (lf 801728704132038670) (lf 44535523156041) (lf 44535523156041)) (lf 1729448235124916288)) (node (node (lf 10330573028832560988180) (lf 7600977371862391160848) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339638579221) (lf 7600977398250670227520) (lf 31339638579221) (lf 31339638579221)) (node (lf 974919) (lf 936830093601931284) (lf 974919) (lf 974919)) (lf 3309873))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 8264925058224903012382) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691307167) (lf 792721504474628104) (lf 106115691307167) (lf 106115691307167)) (node (lf 15369543845) (lf 792724797909237798) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731940491) (lf 1080971124630487086) (lf 9731940491) (lf 9731940491)) (node (lf 59927477755949) (lf 819750793317351470) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485861384) (lf 765699906978791436) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856913457) (lf 936846584397135922) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 97317584773261) (lf 14228676692) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416622125) (lf 16107044916) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 7010555459613533536270) (lf 62128917192777) (lf 62128917192777)) (lf 3178765)) (node (node (lf 7969822190145161576596) (lf 7084261376612771282968) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091763) (lf 131954281152576) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288969) (lf 882798996190953514) (lf 6510288969) (lf 6510288969)) (lf 3277117))) (node (node (node (lf 10000375941) (lf 878297594512916496) (lf 10000375941) (lf 10000375941)) (node (lf 15637815463) (lf 10603675678) (lf 15637815463) (lf 15637815463)) (node (lf 4362575929) (lf 765686707470549000) (lf 4362575929) (lf 4362575929)) (node (lf 66528037642313) (lf 7010564482205951082538) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 1080971125167358006) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189349415) (lf 7822320302841473335342) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 747674507984289804) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 1044936275868319800) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 29138736029715) (lf 8855148803294062952464) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702701) (lf 136351656640566) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579145) (lf 1044913186124136462) (lf 132505178579145) (lf 132505178579145)) (lf 3424537)) (node (node (lf 10551960982613777367054) (lf 864774695634239512) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35737953558553) (lf 131954818023496) (lf 35737953558553) (lf 35737953558553)) (node (lf 778333) (lf 101165808058424) (lf 778333) (lf 778333)) (lf 3457353))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881714614408) (lf 8855392005370522796062) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1613893) (lf 855758700152324104) (lf 1613893) (lf 1613893)) (node (lf 16175145161) (lf 8560226092389193351210) (lf 16175145161) (lf 16175145161))) (node (node (lf 113811198828687) (lf 900827140743299136) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637770711055) (lf 9150666020136072118318) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139599) (lf 7010591487311040937996) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577781943) (lf 7674728344649111994430) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 1116971880478572560) (lf 3691192343) (lf 3691192343)) (node (lf 16174686353) (lf 1008922871206674490) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 6567833605142233874452) (lf 1744981) (lf 1744981)) (lf 3162407)) (node (node (lf 123708011454623) (lf 8265006119719660945432) (lf 123708011454623) (lf 123708011454623)) (node (lf 16711688377) (lf 123159127523406) (lf 16711688377) (lf 16711688377)) (node (lf 15101264080) (lf 7010528450110397169700) (lf 15101264080) (lf 15101264080)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 10773348927599370608674) (lf 116558433779736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738356244527) (lf 7231754255613330292744) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 1044925280483246116) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 918828887084204067) (lf 2885804043) (lf 2885804043)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486430125394151096454) (lf 6567680478356856487948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957436235982) (lf 8560145030894435418160) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10035389090457605750792) (lf 954875284275494988) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 131403384971407) (lf 13422362676) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412361) (lf 6272631653468280750094) (lf 53331750412361) (lf 53331750412361)) (lf 3219847)) (node (node (lf 88520954929301) (lf 8855364976076177129488) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286629) (lf 112163071557696) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777863) (lf 855774099891798052) (lf 1777863) (lf 1777863)) (lf 3227955))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 12282290311) (lf 819741997224329246) (lf 12282290311) (lf 12282290311)) (node (lf 105565935550622) (lf 882793497022201864) (lf 105565935550622) (lf 105565935550622)) (node (lf 7449927719) (lf 882796790993616934) (lf 7449927719) (lf 7449927719))) (node (node (lf 11611021453) (lf 109964249595956) (lf 11611021453) (lf 11611021453)) (node (lf 59926403915789) (lf 1080959575597154350) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 882793497290637324) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584194665) (lf 7674701316454277955634) (lf 7584194665) (lf 7584194665))) (node (node (lf 114909770817673) (lf 1117024659922944112) (lf 114909770817673) (lf 114909770817673)) (node (lf 62126769446959) (lf 1116992771199549494) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 7231925395697705566222) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326221)) (node (node (lf 3959676955) (lf 9150296712871999160344) (lf 3959676955) (lf 3959676955)) (node (lf 105015777091735) (lf 8855355999663247949896) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973286937) (lf 828759099197292592) (lf 5973286937) (lf 5973286937)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 89619861815312) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 8265006123018195828766) (lf 12416589989) (lf 12416589989)) (node (lf 106115691389105) (lf 8560054936911655288840) (lf 106115691389105) (lf 106115691389105)) (node (lf 13282196226605860044872) (lf 828755797172748330) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 87420906365067) (lf 109964249595962) (lf 87420906365067) (lf 87420906365067)) (node (lf 34637904994343) (lf 7600977388355065577518) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551661581) (lf 6789167508031340363788) (lf 59928551661581) (lf 59928551661581)) (node (lf 1085498367650955440) (lf 104460852903996) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46732801155093) (lf 9150359758868735950864) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702673) (lf 1008911876090232890) (lf 11879702673) (lf 11879702673)) (node (lf 132505178579089) (lf 87970863218708) (lf 132505178579089) (lf 132505178579089)) (lf 3359007)) (node (node (lf 105014031999119) (lf 1116976278525083672) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524816023605) (lf 9150512914241415659596) (lf 66524816023605) (lf 66524816023605)) (node (lf 614427) (lf 127554087092284) (lf 614427) (lf 614427)) (lf 3539277))) (node (node (node (lf 9739988966106397196292) (lf 13087473688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 123155906297886) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 74774038937608) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742763) (lf 6789203556619568693296) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842271574581174410) (lf 1008913531800387648) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 91277957943850287122169870) (lf 864791188308672564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 936825693676208140) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121032761) (lf 8781695118660283990078) (lf 8121032761) (lf 8121032761))) (node (node (lf 10268893319) (lf 9664151568) (lf 10268893319) (lf 10268893319)) (node (lf 63225610018867) (lf 1080987063388209210) (lf 63225610018867) (lf 63225610018867)) (node (lf 12544200349672429731860) (lf 6789203541226405904404) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3309863)) (node (node (lf 12953329809) (lf 7822320290746845429784) (lf 12953329809) (lf 12953329809)) (node (lf 34638710399027) (lf 8855446078252865290324) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709555343520) (lf 765702103854563364) (lf 123709555343520) (lf 123709555343520)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 11611185285) (lf 9150666008041444212760) (lf 11611185285) (lf 11611185285)) (node (lf 35738356146207) (lf 639585917903945736) (lf 35738356146207) (lf 35738356146207)) (node (lf 7315693637) (lf 855774096402137124) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 11544059948) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 113261241024556) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 639588120148426764) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407076245678) (lf 1044931877821808688) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 97316511015053) (lf 13691543628) (lf 97316511015053) (lf 97316511015053)) (node (lf 131404458745999) (lf 13690830900) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412305) (lf 747675607495917582) (lf 53331750412305) (lf 53331750412305)) (lf 3482023)) (node (node (lf 88520954912905) (lf 116557896908816) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782356) (lf 9150512907644345892928) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1630359) (lf 801732003874881574) (lf 1630359) (lf 1630359)) (lf 3506487))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 819741997492781086) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 6493992579054663139336) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 1071947978161750054) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758734477) (lf 131954482479156) (lf 13758734477) (lf 13758734477)) (node (lf 95119232770189) (lf 100067235512366) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 6493992581253686394892) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194609) (lf 882806686598266936) (lf 7584194609) (lf 7584194609))) (node (node (lf 7674638256168252833928) (lf 16644333688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672337) (lf 109963377180726) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858316945) (lf 828740404009959438) (lf 114912858316945) (lf 114912858316945)) (lf 3408145)) (node (node (lf 1310868) (lf 94568200896536) (lf 1310868) (lf 1310868)) (node (lf 9076653869361651925158) (lf 113263120072776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 1044931881311469616) (lf 16711885013) (lf 16711885013)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 918841536031588368) (lf 2617319431) (lf 2617319431)) (node (lf 15637880997) (lf 7822320294045380313118) (lf 15637880997) (lf 15637880997)) (node (lf 869299194036617376) (lf 7010555456314998652936) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904835915977) (lf 1044928579018129450) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113809185431687) (lf 123158389325882) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123601455) (lf 112161863598126) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939109294114897932) (lf 8560054939110678544396) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2040037) (lf 107759387836476) (lf 2040037) (lf 2040037))) (node (node (lf 10268876947) (lf 7379481334988652527632) (lf 10268876947) (lf 10268876947)) (node (lf 132503030849681) (lf 954873077803057210) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353681) (lf 738671706776043540) (lf 132506252353681) (lf 132506252353681)) (lf 3490079)) (node (node (lf 104464276177038) (lf 8855256894083166552088) (lf 104464276177038) (lf 104464276177038)) (node (lf 11511308769138242404404) (lf 8855446073854818779212) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6241820749) (lf 107762877825092) (lf 6241820749) (lf 6241820749)) (lf 3457359))) (node (node (node (lf 9740205143287027277828) (lf 878301993499017246) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 90068884478223274941366282) (lf 783720896652492844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172896167502018) (lf 8560145008904202862600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13429734148749317144620) (lf 7010591507102250238000) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 26939175854093) (lf 12886237248) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403519221931) (lf 123151745237044) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967695) (lf 855760902262603788) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712016089) (lf 1044949470007853136) (lf 16712016089) (lf 16712016089))) (node (node (lf 10671546503) (lf 8265006115321614434320) (lf 10671546503) (lf 10671546503)) (node (lf 92487031319406406267060242) (lf 16107044922) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14295802005) (lf 828743699323617300) (lf 14295802005) (lf 14295802005)) (lf 3244331)) (node (node (lf 123708011454609) (lf 7822338305145354944536) (lf 123708011454609) (lf 123708011454609)) (node (lf 11584834534455804051482) (lf 131955623329876) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 942183) (lf 6789203550022498926628) (lf 942183) (lf 942183)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 417827) (lf 8265069170114444247064) (lf 417827) (lf 417827)) (node (lf 35738221977645) (lf 136355548954736) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892581) (lf 8781451909986754379812) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 918841536971112478) (lf 110511187435657) (lf 110511187435657)) (node (lf 95669055742114) (lf 918828887084269612) (lf 95669055742114) (lf 95669055742114)) (node (lf 1630279) (lf 8560226073697495678984) (lf 1630279) (lf 1630279)) (node (lf 62129856700463) (lf 882802288551755824) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175837705) (lf 954873085252239432) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458762415) (lf 1080969471201902644) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074416623758) (lf 6272559595874242691086) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8121098305)) (node (node (lf 31337759285257) (lf 8265042144118633463824) (lf 31337759285257) (lf 31337759285257)) (node (lf 100067571941522) (lf 8265042170506912530496) (lf 100067571941522) (lf 100067571941522)) (node (lf 974937) (lf 1044916484390223892) (lf 974937) (lf 974937)) (lf 3211569))) (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 6715398556030482104350) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11732417495893935570990) (lf 7674512142180183867400) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15638241445) (lf 765703200144965670) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270329483274) (lf 927837191689322542) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877828) (lf 7010429357724455305228) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856946225) (lf 8781478939281100046386) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520417976457) (lf 1080980471888609364) (lf 88520417976457) (lf 88520417976457)) (node (lf 8781505959783715618958) (lf 1080987063388209204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 765690009226657806) (lf 62128917192781) (lf 62128917192781)) (lf 3227913)) (node (node (lf 119309428072601) (lf 136349106503696) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638441930791) (lf 8855446067257749012544) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385289) (lf 828755800662409258) (lf 5973385289) (lf 5973385289)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3211649) (lf 10000343173) (lf 10000343173)) (node (lf 15637733541) (lf 100066161770526) (lf 15637733541) (lf 15637733541)) (node (lf 4362592313) (lf 747672308961034248) (lf 4362592313) (lf 4362592313)) (node (lf 15503777959) (lf 7674638261661448142890) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 900827140072210486) (lf 25840603766799) (lf 25840603766799)) (node (lf 95119165653132) (lf 7600923345159537033262) (lf 95119165653132) (lf 95119165653132)) (node (lf 8560262142083443769480) (lf 7674584201973245181964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7583965233) (lf 7674701319752812838968) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013723795) (lf 83572547584016) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 9150593966940080570422) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085573265) (lf 78072573820942) (lf 123709085573265) (lf 123709085573265)) (lf 3277077)) (node (node (lf 10551960965571011592206) (lf 9150368770466037219352) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953558581) (lf 8855446071655795523656) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885001) (lf 97867273175090) (lf 16711885001) (lf 16711885001)) (lf 3375433))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (node (lf 15637880969) (lf 112160789856286) (lf 15637880969) (lf 15637880969)) (node (lf 565315) (lf 8560090965708674318344) (lf 565315) (lf 565315)) (node (lf 15638241481) (lf 7674728333653995716650) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955787) (lf 1335354) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770743823) (lf 116559910174766) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758922892) (lf 7674638245168773726220) (lf 13758922892) (lf 13758922892)) (node (lf 8121147447) (lf 127550597431356) (lf 8121147447) (lf 8121147447))) (node (node (lf 954846693886673028) (lf 79168729939984) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 132503030833297) (lf 1080976068271767610) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906933904) (lf 6494019607249497178132) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3260709)) (node (node (lf 123705863954585) (lf 7527136356769936703512) (lf 123705863954585) (lf 123705863954585)) (node (lf 16711622839) (lf 136353133035596) (lf 16711622839) (lf 16711622839)) (node (lf 6510321745) (lf 6567806592340562624548) (lf 6510321745) (lf 6510321745)) (lf 3391829)))) (node (node (node (node (lf 548871) (lf 3342691) (lf 548871) (lf 548871)) (node (lf 1466531) (lf 8265096191712208519192) (lf 1466531) (lf 1466531)) (node (lf 1423172670715232300) (lf 6272523563778688778248) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1892515) (lf 855774093315112996) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 1116999920575774750) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 6051171644292049518604) (lf 13490512007) (lf 13490512007)) (node (lf 132507192058031) (lf 1071953475719888944) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10035389073414974177288) (lf 13423108168) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403384971431) (lf 1008916274136809524) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412365) (lf 87970460172302) (lf 53331750412365) (lf 53331750412365)) (lf 3162371)) (node (node (lf 84628054252196339615170568) (lf 8855355968876922372112) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33538661834789) (lf 8265060184905422045248) (lf 33538661834789) (lf 33538661834789)) (node (lf 581655) (lf 765702107344224292) (lf 581655) (lf 581655)) (lf 3326257))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 8855220868584682405918) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015642808479) (lf 801728703729385480) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892455) (lf 7674638259462424887334) (lf 1892455) (lf 1892455))) (node (node (lf 11610988683) (lf 11678277678) (lf 11610988683) (lf 11610988683)) (node (lf 59926672416781) (lf 864786790262145070) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614661) (lf 792721504743063564) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584211025) (lf 1044932977064640562) (lf 7584211025) (lf 7584211025))) (node (node (lf 114909770817677) (lf 1080987068958376032) (lf 114909770817677) (lf 114909770817677)) (node (lf 26941189365777) (lf 16643981364) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750363153) (lf 7674638246268285353998) (lf 53331750363153) (lf 53331750363153)) (lf 3195149)) (node (node (lf 7969822186296669536392) (lf 7600770210677578252312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107957927) (lf 136352327729216) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 1044928582776586282) (lf 8120967257) (lf 8120967257)) (lf 3244351))) (node (node (node (lf 11074117765) (lf 79168327147536) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 7527136360068471586846) (lf 12416508041) (lf 12416508041)) (node (lf 4362575921) (lf 7010528434717234380808) (lf 4362575921) (lf 4362575921)) (node (lf 13282196226605860044900) (lf 801734199408476202) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81604190059559036492267526) (lf 12215148598) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994347) (lf 8265042160611307880494) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162629) (lf 8781397853597086302220) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789224625) (lf 882809985133166652) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46730922074131) (lf 86871082516496) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783085) (lf 918839882200645690) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 765699907515662356) (lf 114912724066449) (lf 114912724066449)) (lf 3473689)) (node (node (lf 86441664369572064459407374) (lf 918817891967991832) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524816023607) (lf 136352864600136) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 104464342564924) (lf 761931) (lf 761931)) (lf 3375437))) (node (node (node (lf 7305658333200028598407) (lf 1080971123154092056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279761125512) (lf 116558836432926) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734412161093) (lf 882780298319200264) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016073) (lf 936842188229836842) (lf 16712016073) (lf 16712016073))) (node (node (lf 6420178585566483398790) (lf 918841539252813888) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61027123585063) (lf 131953073193006) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028331806735) (lf 828739304498331660) (lf 61028331806735) (lf 61028331806735)) (node (lf 136356019617974) (lf 8560172060188781084734) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 3691241495) (lf 9664102416) (lf 3691241495) (lf 3691241495)) (node (lf 132504104607889) (lf 1080980466318344250) (lf 132504104607889) (lf 132504104607889)) (node (lf 51132995510293) (lf 6789194534027151147028) (lf 51132995510293) (lf 51132995510293)) (lf 3211559)) (node (node (lf 10805780625) (lf 8855301930079440338968) (lf 10805780625) (lf 10805780625)) (node (lf 136902151184537) (lf 9150666037728258162766) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709555343520) (lf 7231889378995314442276) (lf 123709555343520) (lf 123709555343520)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 8855446045267516456984) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356244511) (lf 7674476113383164837896) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315726437) (lf 90167201726500) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 918828892922937388) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416811) (lf 109962706092076) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 6789041407241773760524) (lf 1646665) (lf 1646665)) (node (lf 131957436235950) (lf 8560226095687728234544) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10035389090457605734408) (lf 1008918479804039244) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015105872015) (lf 1008918473160097844) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434569) (lf 738668408241160206) (lf 62127843434569) (lf 62127843434569)) (lf 3227907)) (node (node (lf 84122774184073) (lf 9150512881256066826256) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538930286613) (lf 7822347334334842257472) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023641) (lf 90170691780644) (lf 2023641) (lf 2023641)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 86865311334430) (lf 15503646887) (lf 15503646887)) (node (lf 105565935485086) (lf 936836692550746120) (lf 105565935485086) (lf 105565935485086)) (node (lf 16040927463) (lf 936839987327369254) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758505101) (lf 123156241842228) (lf 13758505101) (lf 13758505101)) (node (lf 59927477723149) (lf 11677368366) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455598217) (lf 1044923083876270092) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722695761) (lf 8560145031993947045938) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114910844690577) (lf 1117024662070427760) (lf 114910844690577) (lf 114910844690577)) (node (lf 62125695688721) (lf 12214288438) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858317001) (lf 801718806245687310) (lf 114912858317001) (lf 114912858317001)) (lf 3162383)) (node (node (lf 10805747853) (lf 86871619387416) (lf 10805747853) (lf 10805747853)) (node (lf 135802505339063) (lf 112163608428616) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901657) (lf 96767761154096) (lf 8120901657) (lf 8120901657)) (lf 3473729))) (node (node (node (lf 13221798021) (lf 107212047859728) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 8855301933377975222302) (lf 11879620745) (lf 11879620745)) (node (lf 106115691389089) (lf 765686710691774472) (lf 106115691389089) (lf 106115691389089)) (node (lf 13282196226605860028488) (lf 855777391849996330) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 96216999387275) (lf 113260637044794) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189316623) (lf 8265060175009817395246) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 765688906493804556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507124760752) (lf 1071961172301299772) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10182836929063844724740) (lf 94567664025616) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16174686383) (lf 1080969471201902650) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353737) (lf 6272631656766815633428) (lf 132506252353737) (lf 132506252353737)) (lf 3408159)) (node (node (lf 87971601760398) (lf 10200973336) (lf 87971601760398) (lf 87971601760398)) (node (lf 66524279119897) (lf 113263388508236) (lf 66524279119897) (lf 66524279119897)) (node (lf 12765570287955020955674) (lf 10738303036) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3359055))) (node (node (node (lf 9740205138888510980100) (lf 89620801290270) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 9150666011339979096094) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111747322053) (lf 1071931485487333384) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449960491) (lf 801737494722134064) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842271574581174406) (lf 1080969474624847936) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524510375) (lf 900819985864507444) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929432590) (lf 1044912086343712780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13872496543862660726840) (lf 1071961172301676606) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282175639) (lf 7379562399781945344016) (lf 12282175639) (lf 12282175639)) (node (lf 92484965266054652776169490) (lf 1117015860944044090) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544182333624451366932) (lf 801722101559345172) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3326247)) (node (node (lf 15100813457) (lf 8265042148516679974936) (lf 15100813457) (lf 15100813457)) (node (lf 34638710399019) (lf 9150593983432754987092) (lf 34638710399019) (lf 34638710399019)) (node (lf 843877) (lf 792723698397610020) (lf 843877) (lf 843877)) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 131951596797976) (lf 15369347237) (lf 15369347237)) (node (lf 34638576148527) (lf 7010402333927667777544) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315693605) (lf 882795694166409252) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 13087637548) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124898317) (lf 8265096202707324796972) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874309) (lf 8781289767206029213708) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 8781695110963702595632) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 13691805772) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010555477762724118670) (lf 1117005965339246644) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434513) (lf 6789167509130851991566) (lf 62127843434513) (lf 62127843434513)) (lf 3514795)) (node (node (lf 101715631349909) (lf 8855446040869469945872) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363446580124630417428) (lf 113262583201856) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2023575) (lf 91270203015206) (lf 2023575) (lf 2023575)) (lf 3522871))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 7084369466302363254814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356260921) (lf 738665109706276872) (lf 35738356260921) (lf 35738356260921)) (node (lf 16577847527) (lf 936839989206581286) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 1335348) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 864786790262194222) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769540) (lf 6789140486433576091660) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722499121) (lf 936849882932019256) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1204243) (lf 16644595832) (lf 1204243) (lf 1204243)) (node (lf 62126769446929) (lf 112162400469046) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085573321) (lf 855761998687207438) (lf 123709085573321) (lf 123709085573321)) (lf 3440913)) (node (node (lf 1310860) (lf 783709901536215064) (lf 1310860) (lf 1310860)) (node (lf 9076653869361651925142) (lf 8265096218100487585864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368537) (lf 96767761547312) (lf 14564368537) (lf 14564368537)) (lf 3195205))) (node (node (node (lf 2617368583) (lf 1008913528579162128) (lf 2617368583) (lf 2617368583)) (node (lf 15637717129) (lf 8855337962174994251806) (lf 15637717129) (lf 15637717129)) (node (lf 106115624272048) (lf 7674638242969750470664) (lf 106115624272048) (lf 106115624272048)) (node (lf 16712016103) (lf 93465736609834) (lf 16712016103) (lf 16712016103))) (node (node (lf 96217938927759) (lf 131952334995514) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060943) (lf 8855364992568851546158) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 765688909715030028) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040021) (lf 1071964470836232252) (lf 2040021) (lf 2040021))) (node (node (lf 14295408787) (lf 7527055287578597376016) (lf 14295408787) (lf 14295408787)) (node (lf 12953460909) (lf 1008916274136809530) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609906966728) (lf 7010501419716539875348) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3522847)) (node (node (lf 10805829785) (lf 9150404799263056248856) (lf 10805829785) (lf 10805829785)) (node (lf 12953526455) (lf 9150593979034708475980) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 127554087125096) (lf 794719) (lf 794719)) (lf 3490127))) (node (node (node (lf 84122371432583) (lf 107212987383838) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884532266470469812234) (lf 7527055302971760164908) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7822338331541218279556) (lf 8781505937789120135176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 110016382146554406048989228) (lf 7674674293757002055728) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44531361898509) (lf 13087801408) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015240155303) (lf 131948912001076) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405532684431) (lf 936825695555420172) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712016057) (lf 8781695128555888640080) (lf 16712016057) (lf 16712016057))) (node (node (lf 12282224791) (lf 8855301925681393827856) (lf 12282224791) (lf 12282224791)) (node (lf 100067571941522) (lf 16643981370) (lf 100067571941522) (lf 100067571941522)) (node (lf 118761551593620) (lf 7674674278363839266836) (lf 118761551593620) (lf 118761551593620)) (lf 3309867)) (node (node (lf 8265006124671624741008) (lf 8265060162915189489688) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11584834533905444192282) (lf 136353669906516) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 843843) (lf 801730897652367396) (lf 843843) (lf 843843)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 8855364980474223640600) (lf 1351843) (lf 1351843)) (node (lf 11658630518499585720364) (lf 801737496265637936) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1876163) (lf 828752495416639524) (lf 1876163) (lf 1876163))) (node (node (lf 13490069641) (lf 954870333990141982) (lf 13490069641) (lf 13490069641)) (node (lf 783720904639398026) (lf 1080958476085526572) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302198343) (lf 936823496532164616) (lf 5302198343) (lf 5302198343)) (node (lf 13503521126143666995246) (lf 936845484885508144) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 44531361882121) (lf 1008916280780783688) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403519221903) (lf 1116998268757737524) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855776862350) (lf 6493920524759159963662) (lf 130855776862350) (lf 130855776862350)) (lf 8120967233)) (node (node (lf 10330428896601853558792) (lf 8855337954478412857360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538930286643) (lf 8855337980866691924032) (lf 33538930286643) (lf 33538930286643)) (node (lf 729111) (lf 81371108704276) (lf 729111) (lf 729111)) (lf 3244337))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109418018) (lf 783713200473751582) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 106115691372719) (lf 738678308946083848) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876165) (lf 7010528451209908797478) (lf 1876165) (lf 1876165))) (node (node (lf 9887797121270128132100) (lf 954858789453594670) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59926672416805) (lf 131952938975276) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 738678309214519308) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584211049) (lf 855781789896507442) (lf 7584211049) (lf 7584211049))) (node (node (lf 97316510998665) (lf 1117009268907638868) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959233624260750) (lf 15033172020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 6789194530728616263694) (lf 53331750395921) (lf 53331750395921)) (lf 3293449)) (node (node (lf 6789122479188201341064) (lf 6420178589958019465240) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307680295) (lf 123158187999296) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 93469226270762) (lf 8120901717) (lf 8120901717)) (lf 3178813))) (node (node (node (lf 11074084997) (lf 3277185) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 864777994169171998) (lf 12416589991) (lf 12416589991)) (node (lf 4362592305) (lf 7674593206973476683784) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266164902) (lf 792727000153718826) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 1008913531129298998) (lf 43432789811215) (lf 43432789811215)) (node (lf 96768634421388) (lf 8855301942174068244526) (lf 96768634421388) (lf 96768634421388)) (node (lf 8560262142083443753096) (lf 8560027917512914272268) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507192074449) (lf 8560226100085774745656) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 97866602414227) (lf 7084261372214724771856) (lf 97866602414227) (lf 97866602414227)) (node (lf 11216124835161333678096) (lf 123157516910646) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178595473) (lf 1071934784022216718) (lf 132505178595473) (lf 132505178595473)) (lf 3375385)) (node (node (lf 10551960982613777399830) (lf 95667712540696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 31339772813337) (lf 9150593976835685220424) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564270233) (lf 101165807665208) (lf 14564270233) (lf 14564270233)) (lf 3408201))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (node (lf 828759099600830600) (lf 113260301500446) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1614019) (lf 828737102253850632) (lf 1614019) (lf 1614019)) (node (lf 136905372803273) (lf 8560172049193664806954) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938911367) (lf 548922) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123585067) (lf 8855446057362144362542) (lf 61027123585067) (lf 61027123585067)) (node (lf 114362968211596) (lf 792710507479302156) (lf 114362968211596) (lf 114362968211596)) (node (lf 16712130791) (lf 1071984262045827132) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1008885487811067920) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 13690830906) (lf 12953460881) (lf 12953460881)) (node (lf 8855446076609772716176) (lf 765693304540315668) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3309861)) (node (node (lf 106113677910161) (lf 7600923333064909127704) (lf 106113677910161) (lf 106113677910161)) (node (lf 136901614297241) (lf 9150539936938691559502) (lf 136901614297241) (lf 136901614297241)) (node (lf 12986944728738600517712) (lf 6789167521225479897124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8855392002071987912728) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 6493884492663606050824) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 882795691481989156) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 10940039198) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 1008900880973905964) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503843527) (lf 6124958620587021942796) (lf 15503843527) (lf 15503843527)) (node (lf 132507191861423) (lf 7231979457584931782704) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82209907429028706310520840) (lf 13423370312) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 105015105904783) (lf 1080973869248479284) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434573) (lf 936836692953399310) (lf 62127843434573) (lf 62127843434573)) (lf 3187075)) (node (node (lf 10330573028832560988168) (lf 9150503874056812068880) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33538661834773) (lf 8855355995265201438784) (lf 33538661834773) (lf 33538661834773)) (node (lf 974871) (lf 792723705108496420) (lf 974871) (lf 974871)) (lf 3162419))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 9150368773764572102686) (lf 12282355879) (lf 12282355879)) (node (lf 864796144030826654) (lf 828750301493657608) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449944167) (lf 828753594928267302) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758472331) (lf 13087653934) (lf 13758472331) (lf 13758472331)) (node (lf 33538124849165) (lf 900815587817979950) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 828750301762093068) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584210993) (lf 97863783120946) (lf 7584210993) (lf 7584210993))) (node (node (lf 114910844559501) (lf 1117015865977405536) (lf 114910844559501) (lf 114910844559501)) (node (lf 62125695688749) (lf 864791188308705334) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843385361) (lf 6789203537927871021070) (lf 62127843385361) (lf 62127843385361)) (lf 3244301)) (node (node (lf 7969822190145161576584) (lf 8264852997332330070040) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107957911) (lf 7600977402648716738632) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288921) (lf 93469226663978) (lf 6510288921) (lf 6510288921)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 107212047810576) (lf 13221601413) (lf 13221601413)) (node (lf 15637880999) (lf 7600923336363444011038) (lf 15637880999) (lf 15637880999)) (node (lf 4362543153) (lf 7231889363602151653384) (lf 4362543153) (lf 4362543153)) (node (lf 13282160193960349040712) (lf 828755793951522858) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81605370723237347941498886) (lf 13087719478) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189349391) (lf 8855337970971087274030) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 6494019602851450667020) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124957392) (lf 936853181466918972) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 46732801122323) (lf 774698304234946576) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 927847081589604410) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 792721505279934484) (lf 132506252353741) (lf 132506252353741)) (lf 3490073)) (node (node (lf 105014166282391) (lf 954846689523826712) (lf 105014166282391) (lf 105014166282391)) (node (lf 66524279136281) (lf 8265069198701746569292) (lf 66524279136281) (lf 66524279136281)) (node (lf 761883) (lf 107762877497404) (lf 761883) (lf 761883)) (lf 3391821))) (node (node (node (lf 1122313) (lf 1116999920173121560) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230536) (lf 8855446048566051340318) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926681079912863791333380) (lf 936823494652952584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579048063176) (lf 1044928579286925354) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600770206283894702214) (lf 954870336271843392) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026049777679) (lf 136351119769646) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 855760899175579660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2039929) (lf 8560226103384309628990) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 100065222246416) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320592) (lf 1117009263874179130) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544200349672429731908) (lf 792714902304587796) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3227943)) (node (node (lf 12953329817) (lf 9150449835259330035736) (lf 12953329817) (lf 12953329817)) (node (lf 16711622809) (lf 131955220676686) (lf 16711622809) (lf 16711622809)) (node (lf 15101264032) (lf 7674611236765148987428) (lf 15101264032) (lf 15101264032)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 9150593950447406153752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356211759) (lf 6272532570977943535624) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047258181) (lf 1071946878650122276) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 1080958479508570156) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898341) (lf 8855355984270085161004) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259987013) (lf 639588116927201292) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080995317645164718) (lf 936845486764720176) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 79724190736521) (lf 1080976073842098252) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458746023) (lf 1080976068271767604) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523123217) (lf 738668411462385678) (lf 44535523123217) (lf 44535523123217)) (lf 3252619)) (node (node (lf 101715094462613) (lf 113259361976336) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638464533) (lf 8265069192104676802624) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777815) (lf 765703206855852070) (lf 1777815) (lf 1777815)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 15503515783) (lf 1116979577059967006) (lf 15503515783) (lf 15503515783)) (node (lf 864796144030826654) (lf 87970057912328) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577798375) (lf 1044926379994873894) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 123158389325876) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292645) (lf 819750793585803310) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 87970326347788) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722695729) (lf 855781792983531570) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6493974569610265067656) (lf 16107462768) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35737416605713) (lf 9150449851752004452406) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573325) (lf 828740400788733966) (lf 123709085573325) (lf 123709085573325)) (lf 3293455)) (node (node (lf 10738630796) (lf 7822194189957278826520) (lf 10738630796) (lf 10738630796)) (node (lf 105015642841255) (lf 8265069196502723313736) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 855780696961564720) (lf 15101272277) (lf 15101272277)) (lf 3506497))) (node (node (node (lf 1105927) (lf 878307490117713936) (lf 1105927) (lf 1105927)) (node (lf 15637815461) (lf 9150449838557864919070) (lf 15637815461) (lf 15637815461)) (node (lf 106115691323553) (lf 8781415865796572561416) (lf 106115691323553) (lf 106115691323553)) (node (lf 136905372803303) (lf 882798990016872490) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113809185431691) (lf 116561319460922) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026184060967) (lf 8855355985369596788782) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 7010528436916257636364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1085498367650955440) (lf 936856480001851452) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10182981059645083369476) (lf 783705503489703952) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106114751783057) (lf 1116998268757737530) (lf 106114751783057) (lf 106114751783057)) (node (lf 123709085524113) (lf 6567779561946705330196) (lf 123709085524113) (lf 123709085524113)) (lf 3440927)) (node (node (lf 104464343359638) (lf 7084369463003828371480) (lf 104464343359638) (lf 104464343359638)) (node (lf 66524816023577) (lf 8265096220299510841420) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321749) (lf 130852622024764) (lf 6510321749) (lf 6510321749)) (lf 3408207))) (node (node (node (lf 9740205143286557491204) (lf 107212987334686) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90067113590792198824411146) (lf 131951999451166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907840344261) (lf 7231979435594699227144) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129722466349) (lf 7010564485504485965872) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 1080971125838446656) (lf 1187857) (lf 1187857)) (node (lf 105015240155307) (lf 1116992771199516724) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967751) (lf 76973062193164) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130793) (lf 936856481880997956) (lf 16712130793) (lf 16712130793))) (node (node (lf 10671546515) (lf 7527136352371890192400) (lf 10671546515) (lf 10671546515)) (node (lf 92487031301390908245950482) (lf 15033172026) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564368581) (lf 7010564470111323176980) (lf 14564368581) (lf 14564368581)) (lf 3162411)) (node (node (lf 15101075617) (lf 109961363914776) (lf 15101075617) (lf 15101075617)) (node (lf 33539064487979) (lf 123159530176596) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 7674638258362913259556) (lf 876645) (lf 876645)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 136349643374616) (lf 15369281669) (lf 15369281669)) (node (lf 34638576148511) (lf 7674485120582419595272) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778560549) (lf 936838889694953508) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652990688889487364) (lf 878307492130979886) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723179) (lf 116559775957036) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120437257) (lf 720657313635139596) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856946281) (lf 1071953475720282160) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417992841) (lf 13825761358) (lf 88520417992841) (lf 88520417992841)) (node (lf 8781505959783715651750) (lf 13825065012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 765690006005432334) (lf 53331750395977) (lf 53331750395977)) (lf 3547567)) (node (node (lf 101715094446217) (lf 123154966773776) (lf 101715094446217) (lf 101715094446217)) (node (lf 1499191) (lf 8265096213702441074752) (lf 1499191) (lf 1499191)) (node (lf 135254427353238) (lf 91270203408422) (lf 135254427353238) (lf 135254427353238)) (lf 3178809))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 8264961087021922041886) (lf 11879637157) (lf 11879637157)) (node (lf 35738356260913) (lf 7231862342004387381256) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040911047) (lf 6567833617236861780010) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 1597492) (lf 1171471) (lf 1171471)) (node (lf 792728653582860428) (lf 1008901980485533742) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7969930299079227113608) (lf 738667308729532428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584161873) (lf 1044936275599523896) (lf 7584161873) (lf 7584161873))) (node (node (lf 3422724115) (lf 7526956208386795044880) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132681342992) (lf 113261912113206) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178595529) (lf 882783596854083598) (lf 132505178595529) (lf 132505178595529)) (lf 3457297)) (node (node (lf 1212556) (lf 6715398552731947221016) (lf 1212556) (lf 1212556)) (node (lf 9076626847213796245654) (lf 8855392028460266979400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 828760198708920370) (lf 15101272265) (lf 15101272265)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 1080971122617221136) (lf 9597689991) (lf 9597689991)) (node (lf 12416589961) (lf 109961766567966) (lf 12416589961) (lf 12416589961)) (node (lf 106115624272032) (lf 792708308456046600) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638257865) (lf 1071950177185005610) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 131948912074810) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770743847) (lf 9150512897748741242926) (lf 34637770743847) (lf 34637770743847)) (node (lf 13960323268) (lf 6567833600744187363340) (lf 13960323268) (lf 13960323268)) (node (lf 1876181) (lf 1044949469739221052) (lf 1876181) (lf 1876181))) (node (node (lf 10268876933) (lf 8855220860888101011472) (lf 10268876933) (lf 10268876933)) (node (lf 11879686289) (lf 1080973869248479290) (lf 11879686289) (lf 11879686289)) (node (lf 8265082710607389065360) (lf 7674584206371291693076) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3178789)) (node (node (lf 10805829777) (lf 100065759117336) (lf 10805829777) (lf 10805829777)) (node (lf 106115288719513) (lf 123158993305676) (lf 106115288719513) (lf 106115288719513)) (node (lf 778319) (lf 6272640672762163413028) (lf 778319) (lf 778319)) (lf 3539279))) (node (node (node (lf 10268778631) (lf 864780749256523806) (lf 10268778631) (lf 10268778631)) (node (lf 90068884532267569981440010) (lf 95669054717996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412634141899923931268) (lf 7674728314962298044424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429734148749316948012) (lf 8560118009296671146032) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 26939175854089) (lf 918844288233209928) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318524477583) (lf 136347495383092) (lf 97318524477583) (lf 97318524477583)) (node (lf 130855844044998) (lf 1044912086612508684) (lf 130855844044998) (lf 130855844044998)) (node (lf 16711884985) (lf 1071971067906326608) (lf 16711884985) (lf 16711884985))) (node (node (lf 12282159239) (lf 105562780467216) (lf 12282159239) (lf 12282159239)) (node (lf 12215279778) (lf 7527172407557188288576) (lf 12215279778) (lf 12215279778)) (node (lf 729171) (lf 855765297222090772) (lf 729171) (lf 729171)) (lf 3326251)) (node (node (lf 303139) (lf 8855355973274968883224) (lf 303139) (lf 303139)) (node (lf 35738222026805) (lf 9150666047623862812768) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 7010564478907416199204) (lf 942187) (lf 942187)) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 9150512885654113337368) (lf 1368227) (lf 1368227)) (node (lf 11658630518499585720364) (lf 5239505895649074839560) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1876131) (lf 828752498637864996) (lf 1876131) (lf 1876131))) (node (node (lf 13490135177) (lf 1008913529518686238) (lf 13490135177) (lf 13490135177)) (node (lf 94569476931722) (lf 11543150636) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893181639) (lf 8781587002582412951560) (lf 13893181639) (lf 13893181639)) (node (lf 110620845065368920025317422) (lf 1044931877553012784) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44533509398541) (lf 1080973874818842696) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015105904807) (lf 12885426228) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712209) (lf 666610814203101198) (lf 1712209) (lf 1712209)) (lf 7584096321)) (node (node (lf 10330573011789929414664) (lf 109960827043856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339638579237) (lf 109964048269376) (lf 31339638579237) (lf 31339638579237)) (node (lf 680007) (lf 1071938082557100052) (lf 680007) (lf 680007)) (lf 3260721))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 7084333437505344225310) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115691372703) (lf 765699906710355976) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876133) (lf 6789194543922755797030) (lf 1876133) (lf 1876133))) (node (node (lf 9887797121270329483268) (lf 1080959579020197934) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538393350157) (lf 136350985551916) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527527676485877768) (lf 747685508469276684) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129856913489) (lf 882803388063383602) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697043081) (lf 14228414548) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450033) (lf 1117024657037197364) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 792711603769704462) (lf 62127843418129) (lf 62127843418129)) (lf 3326217)) (node (node (lf 7969714099905612644488) (lf 711652307498156056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93696104730989123407855638) (lf 9150666030031676768320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 855777398426681386) (lf 5973385241) (lf 5973385241)) (lf 3244349))) (node (node (node (lf 13221568645) (lf 878285499884830736) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 1008893184392511518) (lf 11879637129) (lf 11879637129)) (node (lf 35738222010417) (lf 6494019600652427411464) (lf 35738222010417) (lf 35738222010417)) (node (lf 1908841) (lf 801734196187250730) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 1080963977066709046) (lf 43433863553039) (lf 43433863553039)) (node (lf 1433647) (lf 105564793733166) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 738667311950757900) (lf 5302231115) (lf 5302231115)) (node (lf 132507192074417) (lf 936849884811231288) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 8264852992934283558928) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333661712) (lf 131953610063926) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709085556937) (lf 7231979438893234110478) (lf 123709085556937) (lf 123709085556937)) (lf 3408153)) (node (node (lf 10551960982613777399822) (lf 819738698689445912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 66524279136309) (lf 123158724870216) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711884953) (lf 855785095008075832) (lf 16711884953) (lf 16711884953)) (lf 3424585))) (node (node (node (lf 11208351879) (lf 878307490654584856) (lf 11208351879) (lf 11208351879)) (node (lf 1044936280432230564) (lf 8265096195010743402526) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630403) (lf 7674674271766769500168) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 882798992701292586) (lf 16712081641) (lf 16712081641))) (node (node (lf 113810124955783) (lf 1597498) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026049810447) (lf 123156980039726) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 828739301277106188) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 130849266565180) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080579607) (lf 1080943082922737680) (lf 2080579607) (lf 2080579607)) (node (lf 16174817457) (lf 13825065018) (lf 16174817457) (lf 16174817457)) (node (lf 696403) (lf 7010528441314304147476) (lf 696403) (lf 696403)) (lf 3326245)) (node (node (lf 123705863954577) (lf 7822284261949826400280) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953526425) (lf 116562057658446) (lf 12953526425) (lf 12953526425)) (node (lf 123709622460577) (lf 765702100633337892) (lf 123709622460577) (lf 123709622460577)) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 9150539907251877609496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356244535) (lf 630578718649188360) (lf 35738356244535) (lf 35738356244535)) (node (lf 126459139604642) (lf 936838887815741476) (lf 126459139604642) (lf 126459139604642))) (node (node (lf 2885787659) (lf 13087522846) (lf 2885787659) (lf 2885787659)) (node (lf 33538393350187) (lf 11543199788) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893165191) (lf 6493893502061884063756) (lf 13893165191) (lf 13893165191)) (node (lf 131407143362735) (lf 7674701315354766327856) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10035389090457605750796) (lf 927853686511222860) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131404458746027) (lf 1117002666804314164) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523155985) (lf 87970460565518) (lf 44535523155985) (lf 44535523155985)) (lf 3195139)) (node (node (lf 10330573028832560971784) (lf 112159850332176) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 29140480991253) (lf 9150503900445091135552) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038938879508502) (lf 90170691387428) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3195187))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 95668115193886) (lf 15503581351) (lf 15503581351)) (node (lf 105565935550638) (lf 87970057519112) (lf 105565935550638) (lf 105565935550638)) (node (lf 7047274535) (lf 855775192826740774) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940485) (lf 107215269134388) (lf 9731940485) (lf 9731940485)) (node (lf 59927477723173) (lf 1008901980485484590) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013061) (lf 87970325954572) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129856716849) (lf 1071954575231516722) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 97317584773257) (lf 15033983072) (lf 97317584773257) (lf 97317584773257)) (node (lf 35737416622097) (lf 1080963973643714614) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192721) (lf 801718803024461838) (lf 62128917192721) (lf 62128917192721)) (lf 3293453)) (node (node (lf 7969822190145161560200) (lf 8855148807692109463576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015777091751) (lf 8265060189303468556360) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 801737501433020464) (lf 8120901705) (lf 8120901705)) (lf 3375425))) (node (node (node (lf 11074183301) (lf 878301992559493136) (lf 11074183301) (lf 11074183301)) (node (lf 15637733513) (lf 7822284265248361283614) (lf 15637733513) (lf 15637733513)) (node (lf 11806208975238779568176) (lf 7674611221371986198536) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13282196222757368004680) (lf 7010591503803715354666) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81605370723245044522893318) (lf 107215269134394) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026184060971) (lf 109962840309806) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 6567806579146423091212) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507124957360) (lf 1044939574134423612) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 46730922074117) (lf 7527046280379342618640) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953460911) (lf 954868679756480570) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556881) (lf 828750302298963988) (lf 123709085556881) (lf 123709085556881)) (lf 3522841)) (node (node (lf 105014166282383) (lf 1008889885857579032) (lf 105014166282383) (lf 105014166282383)) (node (lf 35737953542169) (lf 8855365009061525962828) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 114359947362364) (lf 680011) (lf 680011)) (lf 3457357))) (node (node (node (lf 40133852274697) (lf 10939990040) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936280432214152) (lf 9150593953745941037086) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926681115941660810297348) (lf 1044909887320457224) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 1071950177185398826) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842263877932630150) (lf 1008911880586788928) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61027123585039) (lf 100059450884148) (lf 61027123585039) (lf 61027123585039)) (node (lf 100948774286038799349235726) (lf 882782497342455820) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8121032793) (lf 1044939574403203134) (lf 8121032793) (lf 8121032793))) (node (node (lf 10671562903) (lf 1008885487811117072) (lf 10671562903) (lf 10671562903)) (node (lf 32439284441139) (lf 14227767354) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762089264516544363790356) (lf 7010555462912068419604) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3260711)) (node (node (lf 15100813465) (lf 105563317338136) (lf 15100813465) (lf 15100813465)) (node (lf 1116998273120780440) (lf 136353267253326) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101198496) (lf 8560054952304818077732) (lf 15101198496) (lf 15101198496)) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 123155503644696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356211743) (lf 6493893499862860808200) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258149) (lf 7674701308757696561188) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 1080971124496269356) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 7674485122781442850828) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436039342) (lf 8781587024572645507120) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 88520417992845) (lf 1117004870861127756) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403384938639) (lf 1117004865827602484) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 6789149494732342476814) (lf 62128917192783) (lf 62128917192783)) (lf 3350935)) (node (node (lf 101715631349911) (lf 8855391997673941401616) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661720085) (lf 8855365002464456196160) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023623) (lf 792724804620124198) (lf 2023623) (lf 2023623)) (lf 3408183))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 10603626526) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015575691422) (lf 6272631650169745866760) (lf 105015575691422) (lf 105015575691422)) (node (lf 15638257863) (lf 91266713354278) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758472325) (lf 131952334995508) (lf 13758472325) (lf 13758472325)) (node (lf 97318390292621) (lf 7084369475098456277038) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 6272631652368769122316) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194641) (lf 855785088431390776) (lf 7584194641) (lf 7584194641))) (node (node (lf 7674638247921714299016) (lf 16107724912) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 62126769446957) (lf 105565330604086) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595533) (lf 7231952417295469838350) (lf 132505178595533) (lf 132505178595533)) (lf 3375377)) (node (node (lf 10738630796) (lf 8264916047727113371672) (lf 10738630796) (lf 10738630796)) (node (lf 7010591510958326464662) (lf 8855365006862502707272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 882802294725836848) (lf 14564368585) (lf 14564368585)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 900827137522073616) (lf 1006706695) (lf 1006706695)) (node (lf 12416491657) (lf 105563719991326) (lf 12416491657) (lf 12416491657)) (node (lf 106115288670369) (lf 792708305234821128) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175145191) (lf 936842186350624810) (lf 16175145191) (lf 16175145191))) (node (node (lf 87420906365063) (lf 123156241842234) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637904994319) (lf 9150503890549486485550) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 7674611223571009454092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506722107568) (lf 1044942872669356092) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10182981059645284720644) (lf 7084333429808762830864) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 132504104607919) (lf 12885426234) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178546321) (lf 6789140490831622602772) (lf 132505178546321) (lf 132505178546321)) (lf 3473695)) (node (node (lf 104464343359630) (lf 8264961083723387158552) (lf 104464343359630) (lf 104464343359630)) (node (lf 11511056563710617616408) (lf 116561923440716) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510321741) (lf 882809991307231294) (lf 6510321741) (lf 6510321741)) (lf 3440975))) (node (node (node (lf 9740205143287027277830) (lf 819744752982736926) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267570048622626) (lf 136350046027806) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 117111478853765) (lf 7674701293364533772296) (lf 117111478853765) (lf 117111478853765)) (node (lf 13429734148749317144652) (lf 828759092486406192) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9346855575561) (lf 1116999922857476160) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524510351) (lf 12214255668) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 1071933684510588940) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130745) (lf 1044942872938086468) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159251) (lf 7600923328666862616592) (lf 12282159251) (lf 12282159251)) (node (lf 92487031319405306755432466) (lf 1117024657037197370) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14564368533) (lf 7674647256766074994708) (lf 14564368533) (lf 14564368533)) (lf 3195179)) (node (node (lf 123705863905425) (lf 7600977376260437671960) (lf 123705863905425) (lf 123705863905425)) (node (lf 34638576115755) (lf 9150666041026793046100) (lf 34638576115755) (lf 34638576115755)) (node (lf 876647) (lf 792723701618835492) (lf 876647) (lf 876647)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 94568603549726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 34638576082975) (lf 8781289765007005958152) (lf 34638576082975) (lf 34638576082975)) (node (lf 1908965) (lf 1044925280752042020) (lf 1908965) (lf 1908965))) (node (node (lf 9887797105876965343236) (lf 900815593925050414) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 59926403964941) (lf 8855446056262632734764) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 6272559594774731063308) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211053) (lf 828760191998033970) (lf 7584211053) (lf 7584211053))) (node (node (lf 114908697059465) (lf 13826023502) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781442908838841073806) (lf 1117009263874179124) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 7010528438015769264142) (lf 62127843418185) (lf 62127843418185)) (lf 3178761)) (node (node (lf 119309428007061) (lf 9150666003643397701648) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638441930803) (lf 8855392024062220468288) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777753) (lf 792727003643379754) (lf 1777753) (lf 1777753)) (lf 3211577))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 8855256897381701435422) (lf 12416508069) (lf 12416508069)) (node (lf 4362592317) (lf 7674584199774221926408) (lf 4362592317) (lf 4362592317)) (node (lf 16040911015) (lf 6789194546121779052586) (lf 16040911015) (lf 16040911015))) (node (node (lf 17043571204107) (lf 864791194952532022) (lf 17043571204107) (lf 17043571204107)) (node (lf 96768634470564) (lf 1116988373153038382) (lf 96768634470564) (lf 96768634470564)) (node (lf 8560226109437932765320) (lf 7010501415318493364236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161841) (lf 101162318004280) (lf 7584161841) (lf 7584161841))) (node (node (lf 10134659219) (lf 8264825971336519286800) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 8265096208204882935862) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912858284177) (lf 936826793187835918) (lf 114912858284177) (lf 114912858284177)) (lf 3522833)) (node (node (lf 10738630796) (lf 7600842268271616311320) (lf 10738630796) (lf 10738630796)) (node (lf 9076653869361651826838) (lf 9150539933640156676168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 97867272781874) (lf 16711950553) (lf 16711950553)) (lf 3293509))) (node (node (node (lf 10134560903) (lf 1116999919636250640) (lf 10134560903) (lf 10134560903)) (node (lf 15637881009) (lf 7600977379558972555294) (lf 15637881009) (lf 15637881009)) (node (lf 106115624206496) (lf 801715504489578504) (lf 106115624206496) (lf 106115624206496)) (node (lf 16175145189) (lf 7231979454286396899370) (lf 16175145189) (lf 16175145189))) (node (node (lf 113811198713999) (lf 131954482479162) (lf 113811198713999) (lf 113811198713999)) (node (lf 25841409253391) (lf 113261375242286) (lf 25841409253391) (lf 25841409253391)) (node (lf 114362968211596) (lf 6789194529629104635916) (lf 114362968211596) (lf 114362968211596)) (node (lf 16644866260) (lf 114356457701436) (lf 16644866260) (lf 16644866260))) (node (node (lf 14295441557) (lf 9150368766067990708240) (lf 14295441557) (lf 14295441557)) (node (lf 16174686381) (lf 13422362682) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 738671709997269012) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3195173)) (node (node (lf 12953329823) (lf 1008889885857628184) (lf 12953329823) (lf 12953329823)) (node (lf 136902151184567) (lf 9150666036628746534988) (lf 136902151184567) (lf 136902151184567)) (node (lf 778271) (lf 747687702123823140) (lf 778271) (lf 778271)) (lf 3211601))) (node (node (node (lf 84122371432581) (lf 878307491057238046) (lf 84122371432581) (lf 84122371432581)) (node (lf 96218878664843) (lf 94561892728876) (lf 96218878664843) (lf 96218878664843)) (node (lf 8412670170696942895236) (lf 8560172030501967134728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429734148748914294828) (lf 828759095707631664) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 44531361898505) (lf 927851487487967304) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403519221927) (lf 475188) (lf 131403519221927) (lf 131403519221927)) (node (lf 114363102445710) (lf 6051198666989325418510) (lf 114363102445710) (lf 114363102445710)) (node (lf 1121531562716496056) (lf 1071984262045859944) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6715326495144419672198) (lf 7527172381168909221904) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100067571941522) (lf 7600959383852160712768) (lf 100067571941522) (lf 100067571941522)) (node (lf 778329) (lf 882786895388966932) (lf 778329) (lf 778329)) (lf 3457327)) (node (node (lf 319523) (lf 9150503878454858579992) (lf 319523) (lf 319523)) (node (lf 35738222026797) (lf 131956428636256) (lf 35738222026797) (lf 35738222026797)) (node (lf 876611) (lf 7674647265562168016932) (lf 876611) (lf 876611)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p32975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c15c8c6d190a0e3430986b51846201c1bc800b08c617fc1138c7d0ed23c9c38684c9102e19ea403c5fd06e20894300c7690e1a205c33c4379836a316c12c8c83190a1ad43098c1318da08fc622862f1ede08943b4876b0e1a1c443c08f5b0f1e201c19f834107c20de4300843d01f204ec3378c77183a058c64383b107663df27b7c1b518b609646418c850d6a184c11f8c450c5e0e741d28c771eb61c343b48f6f044e016c60e4f6f840a025c18682889eb71e044068f6e9017087454a8259190608fc622862f1ef609c46308c4f1eb63d5c1b887770e221dac113800b190a184c405421d952a09c46308f430096014c10e804f1846224663e8c13190a139426888909e671e141128a7b8e2a1db24a7c205043e18a463e8c85036a316c60984e509a229ec4a7480b9ee219c43be86010e2e202a54ac28b040a3ccc54a4f7b84e231840da8f851ef63cb27c3c4c909a23c9c63e4f85858e06d462d82051eee319c11f8c451f070b4c7c0cc1d1eff025c1444f7d8aee15e42ce84bf09f7119c03484fb0c7a12427bdc23f1ef3319c7bbc38518d93dd66118f7382820e027b8c67104ed3dbe19f864b08721bb4619819b07dd3db62238f6b8d720cfa7b4c46f18f93d5e1458f569ecf313c62d8f2d05960ed463b4f5b989e0a2c0da8f5a84e309c461181411ecb08141c04f63867e3d863b4883b0f013d7e0be83be84e3051c1388c4f1e760ae40de4f3b8c4e081479d4f338096304c0da8c5b05563212138cf33073a09c479e4f5d8f020d0279ec2050c4e087c009837e84e309c40da8c5b05163cf4633823f04b23cb46418c850ce2184c35a82770eea1c3440b8f129eb708fc12c8c451e5a320c31782250ed61c443bb8f57884609da7aac6130d6a19e27a3c4930ca13d16226833e9e673ccc79e8c669e6709c40da8c5b047e09646228f2d190618bc112876b0e221ddc6428671052609da0dac25118ce3d1c6118f3d03692a0e3b587ab907a1dda0dac23d036a31b2211c671190906d65418c770c4e06d4102842307e23cec6304423840a06d46228a8318ee3d146278f3304a2319c21d83a303fe3d5417c82f7190e3074318805b04561db438a87ab08453d5610286271ea93cce16382e91e653d160da825118ce2a0c63b843b188a189c0ff820505ba0fcc7a9808f0536101413a8f4d0f492a0e0da8c8518da3d5c627829d1e8a012c0298c1318fa13942688a829eb3081410f4f578c4e06d410282f51eab087c102801105093d4e609804b043d048618081209ea31194029862908f93d3e23280530c5211fa090c12118653d3641d8774824304841b64f4b982606cc6194f4980120dd27a3c04f1e8b06d47a1c20515291ca62ca83be836b0aec15a8c8518da304c6278729036a31f43148f37184615e423284e109013cde0a381bc8e5f1fe4397427b8e5a20ac3de41b58576304c01c8c8509a20ad4627808f051608141a4823d04aa0d746228c830c5e06d43868f36836b3214609808f0ce2080463687690eea3cc413c827b183a0b741fa8c7718c20e0400d8021028203ac0e781b48e53023c338820105160814009802d00a631f426880a50e521c343ba827b07ea0e046304f4185ea0a0279fc81b1e7320ac3b048938c3600ec10b48919506224c1c4838f18ce30fc79c821f18b6096411f889119053ce679c8c231e7a09446334f3d872631b279dc3810026087a79cc04f152b189c10f4a7b812e0c9c3238893152a0a12448ca7b188a191c1938a830c5e0b1c4488893002600b40258c13129e3ce46278a9586222a5279cc08f1e6e1c343b48775044a09d41ce836f06f6318279bc72901492a5664386a90daa2a52404c7151012180253dcc4511260c9c53d8f2d1e6b0b4c799cc1d012e0a124a7cc13064e307409b80f9129d17ae2da85ea9e63080402d82df044d31ee39b80f390821d42078c0f1003203ca60aca73133e03145f54981987e31b41cb8c22906f260460a88370a3e14244c8498198f620dc4c2850d130131ee63d8bb10a1e2eda63dc5270a362eb262acc551d8610fc75d4c55888611247664c1f98da11246334c158a5a148428a8bce9313147c3248ef8906f26244c5851312fd20d602c862f044d1f2613682650c4619b238dc71b0f92307c1718c548f930bbc1728c148e37312c60d82e718f51c6641a88370e321c6c3e4874d094e162c0c54f2f90521f22796cc4518b60b246274f2b8b7a15542f540d781ae074a794c5b50b393b262df85ec9cfb14d427f4ddd83fe07f41008ddc898b131436086bb1d91131673e86b31cfd12fe2628591097d3c9e23285790c4a12024d5c2c7018626aa792c5c5035526ae4d280c71355194e41f87e28ca3194c2f986509e47131c26a47db8e361f6a790c5bd0a7617a278fc4870a6613fa78ec4870a053c6e243853b09fd3c662a385e89e2f063478ac75110821d120d7c3e50b8e06b20d2c1af0b2a06923efc7bb107a1f7a789c6710cf13c4631686730d0d3c3e0ba81d89e1b0c5c11d4f0b8c3e19b2784c36f074d3c1e04384c0966b0dbc1fe8398960b105c78245c98d4e1a84771457f8ace15fc2e4857093db27b47838b35078a2c124f6c9ed13b60f0c4e84f07879e0f2457a4f0582d60712781cc87190a1a8c62d4f01809e087a660c14106fd30f60fe8212982330f401b8033182130f6660802f1879) (ReplayFast.packedGroup 6 0x8740da8f2d188a313c10083d718ee0e8c112876b0e221ddc79d8f5707e631b238ac2010ed21dd4113800704f10f5e0aa8c67043a06d47968c45189e080454a8c5b0e2a321c339872b044e001c13c87750e1a1e041eb821d190e06d47968a9518b61ab419f472b952a06d462d87690e1a1e046368f03088e0cfa38ac155036a319c10e8f2d188a313c1008a9506f20e7411287690ed61c3438887810eee1c5460e809115091c561ce8205129e006c1c045fb907a1caa0aacc67188a05541ce83a106f231821ebc44718d9087e19f86b91909055662281b518ce08747968c4f04022a5462d8155000e088c3b4870d18da32143c08f6c82ab212c10c8c450c62321c31585fb0bee17cc633821f043a06d47968c4f04022a540058c5b040a1c5413c8c610eea1ddc38687110f021e743dc876b0446000402a805b183a253c63b844102aa0cfc1ec83d718461a6c37681810282058c3e4802b0ad2124c2328f68929f087c10e81b51e5a2a540058c5b06322aa4226833d155603d421380ea82ab311410e81b51e5a313c1008a950bee09e43bb87110ed6088c00480010eea1c343ce874104da188c633800b18b611041ec86ed02aa1b7a425cc450c62321c31585fb0bee17cc0da826d0c46319c10e8f2d189e080454a800b18b6253c016804b00a6304c4258c7d14f2023c18c827918ee1dd422083a30e1a1e043ce87b9067e0f6434d86ed0f92124c23789558ad21b7a4a7c1b504da188c7ac421f843e2ac44a78c61004208740da8f2d188a313c100820504b2320c3178225073a0dfa10fc011040a25540da826d0c46087a79acc8706323072558c08b043a06d47968c4f04022a54558494f811608740da8f2d189e080454a894f15631dac38887771509253e0458715129e08740da8f2d188a313c1008a9518b60894798839d07420e9460e8c6718ee038412c83191906321c354867304f21dd4386878115611c5610e81b51e5a31146278201152a002c2fb85f90c5e09e464187770ef20964388871518ce1dac3c883a11e92088a558c33f087210c2542c42304f12556045821d036a3cb46228c4f04022a544aa8c85058219c40498279183a258e3bc8a7b1e612556642821d036a3cb46278201152a022c2fb82790eea1c343c08c5b18da31143178c8304b23db4633494f929e319c12c8c83043a06d4796800b18b6321435a8ab0929f022c10e81b51e5a31146278201152a002c4a78c610742321433882790eee1de438887150ed61e4411282230bf23d224a7c0211ec925363398c868e171c2c006471785b20cfa10ec717036a08144a789550c46087c025884b06220c3463b8f030439212e6098a95001606d462d8c1d026e03e44a6421d92aa090c622894f058e08746338a95036a316c220884a92ab253c38b821d152a002c0da8c5b190609b41858c870d522a124a7c717040a3cd4622824319060a1438b8a95129d1c5e00581b518b60ae4609871712aa025c60e8f93026e03e4622824319061afc36b896692ab1c5c10282888e2f06d462d821d18ce31b42238a95058e1c5c1888309061a3c0c6228c7710970cfc7b08f848e2f0b1c0da8c5b043a319c63684470572304c54a800b183a04dc07c884b067a1e0438687690e2e3114121830b1e061b444b34717858e3e1402d8c771f0e089a10eca95036a316c102823f04b2311464181ff0c5e1c5c10e8963057231b4609895505120c3c1888c77183a10f402d80f9044e1da441d8781067925564b182b9047e311413f809712a9258e12c8c83152a0814143894f802202544a7470f8e1e003210ec259190606d462d8c870d522a540058a8504b2320c0da8c5b190e1aa411f8c4512c61c5c00582b918da32147c686d11826087463083f118ee0c3460e813701f2259a10ec259190606d462d86a90cde08147c8843d04393e4612c8c830c262a540da8f3318b5258e4b18259190606d462d8c870d52002c3688afa92c72a540058f9114fe307400581b518b60ae4609813701f2258a7c9cf35057225527c8c2051f1f025c188828895631b5c5584f8d836a316c12c8c83190a1ad411f8c450016321c36882d515612556609800b036a316c60e813701f20b4c4aa4f35952a002c0da8c5b040a3cd453c4a858da22a127c5c1d101d53e260ff82c7044a089c1d2805b18ee0c3460e4f878c620c3c6434f85858e07fc1d18225044618c402d8c87062230727c1c6a90c953df6415881a9ef73d841a241558ad20552780c2051e013de641d878c8e3b1c743a74f77862a31da7b7c0690b39120623284809eb71c543d3840a9e6719e419f880b10312246395880b907a1e0a38bc2c7036a316c1028f828017002c1028627043e004c1c08c61009e308c0258c1300a606d462d8c85055622421bcc20506f9087663b83a906f9002e642800b18c20a2c1bc8c6c8017087438b800b189e201e1fa8c6c8e2f0864145821d001606d462d82b9190a31b4609837918c20e347bb8f8506de308c633823f04b23e1c6228c830c5e089430986b50ee619fc2ffc71710390de610e800b07fa06d462d82051eca0504611839318ce08fc12c837d188a320c1ce83a918ee18bc35a82d11e660cfa138c83b0ed1087610281ff04063114630823f18ce31b41c98f74801709c46308f791ef609c463081b518b608fc12c8c45190618bc54a821d0432)) (q (ReplayFast.packedGroup 6 0x31dc0908c61102209f41d2839f188a0914633427d843a31dc163812118c2002c61f81fd103a321c17c82ff060a313c6228c1d07ee016c048827d0ef220ac3b68222903b18c43168c450492320a408cc8504562044643422b843a31dc163812118c2002c61f81fd05f20bfc1828c4f188a307440e83a500b61de453d822a9023321410e8c77058e0484630800b187e07f4408883d0eee207462782f705e63074622805b074a08ac3c7c76d1056208c3c7481d83fa0fdc14c8f709023321416388210f1f1a7c342472b8af21b7a1ebc6a50d090bee3b6882b10461a1210ec00b187e07f410e8c4505f60c1c18a831318b6313c6438c1d051a19cc7b487790efa20ac3d68761103a0f5c0908c61001630fc7ad838f184607f4109802d007e31f46428f031e4e132433d421d843a31b210fc1fd0ec21db410980010445087610e8c4f024231840058c3f07160a5410e821f189d08760908c61001630fc17a830f18b6321c3188f890ed220ec40b875d100e321c0908c61001630fc0fe8f5b190a3c0c30d866f0cf6084c264803f0439087e7ad875d1076002c61f8f751e923cd2090c72b0016048410f82648e2b0e74217421f9eee1c547ad875d10761dd4090872b0416002c61f81fd043e31dc1da894d070620441448c1d189e3da43c7494d843e31dc7bb87151eb61d7441d8775001630fc0fe8307062a0c4c7b68c4e902309d413747158242204462d421f8e56319c0908c5b08823ddc0058c3f03fa087c1638715189e0c2c6428f030c360a9419f880b04211c5610f82c70e56319c0908c5b08823ddc0058c3f051a3d6c3ae875f107620f43ba8783067e3c0c18b8c1d129e31b210fc72b18ce002c61f812118b61c5462782cb08820a347bb8f5b0ebe20f43c1821e8e2b1cac633812118b611047bb800b187e1c544a68c1d14fe025460982a301f22a067ad880b067929fe1058288929b082c7bf480b90161d7a38ac12118b6082c16b8f8085030e8c3188f5484eb18e47c341219eee31b45588f5b0eba20ec3af883d101e29fc6278715190e2534363800b187e0a046228f49183a09d460f8c3308aa04824a6c2810e56002c1354281841631b45588f5b0eba20ec3af883d101e29fc6278715190e09d43ba894d076a0a0238ac2750eea25343958c670416002c61f81fd0ce61c547b48c45183a0ed412480670476320c31586170de21a943254a7f84ea307c10582f5050529e604a8f40929b0c0c4a6800b187e07f4163830104f2024460e478f990e0a0631f878e84eb0a047bb8c7704ea320c3958c1f18ce002c61f8a7f08861e7c540841b069e29e2140c00b0416307c3958c7704ea09ac1408c8484eb09246228c6d0416307c3958c6707463ddc0058c3f03fa2ac47ad875d10761da413a8c4f1f0a0a0a7c3c06704750a060058c3f05320ac46278c1305e602541404f778e56319c0058c3f072a308c7b9c20b1ee53dd633987149edb321c60e8f698ce60b9c04882789eb7002c61f81fd1eb53d2602d82df03fa3da411385f30bee08447a48f649ed307f43b4876b107620f43ae8777042217d47b24f5b87ae084260fc28b0e56319c0058c3f03fa31b460f8391190a186c1088f5b0ec13d9e07580650b391ea641287a88f3f07f430b86f104220f643af883d0f3d3d9604882df04f11c5617086310e293d5e0e780ea9eab07f417582249e5b025c79642758ed21dd413a4f5388c613442384f499e9a1d723dfc7f90f7d3cb617b828495f709c43ae437f84160dfa395cafb0416002c61f81fd06fa0e741d483ab18ee3114796872b1906185c31782130eba20ec3b48229044a016c16382dd183a3dfc627472b84be1caa796c20b001630fc01d8f749127224c6424afb98da2ac60058c3f055e321213ac2dd07e609dc13a85f7000e08aa555c6350c1d2a5615b8286950b1a744254981891600aa1bdc20b06f5253e048894e8e571cac1d5837c8707082c1c1494f801630fc15081fd04f21e7433983f31eee321a1c1c02107051e3e1bd823a8e57316c1058c450e560b1c1698f811e591cae62d878f10761d74636820b001630fc0fe82a10e56321430d821104262604016803f006e33040a08c7d182618942bc81630dbe06cc0d7478f988a316c3c7837c909719bc33c478f8eea1da4105800b187e07f41ce878f044617dc318800700b6321c60e881104f23e3c6274811801630fc403c2a118d90df6105837c8f931d84202c82b0f4e10123cec1fd051a09d23c7c00b187e07f41ce83ab044a31121bdc01b06f51cae1d6814306fd108e2db859c87af186c642421d98fa002c61f838f184606d60288f2682ab081c0058c3f18da26041c58c6107563302005c1b518b6055411f8c6718da111c0058243190608746278a95190a19c435a86131e65002e10e8c4f036a0f5c7b38c61100e06d421181550486002c36b8afa8e231e14386c82b10210f5e0aa821d189e06d462d820507ad108e0aa81b518b6090c35f8c8287af0b3c1668c87183a18fc0338f0c82ab2a5410e8c4f188a06d4796815504b2320c31783d70e2a1c3440b8c5b1eaa32121ebc21d0846313a0aac21d036a3cb46228c4f0402319c136862302aa0f5c63083a1044a1dac38887770f1e1cac10e8c4f04022a5400582051e02308c09e83750bfa09e40478f528e5708746278201100e3d5a1ebc15518ce) (ReplayFast.packedGroup 6 0x20660ff8f64900718647a941c78bbe071a111c1ff04450dd61038f0c8407080c1ba422783fe089a112c1ff044909e6100827884ef080413b446d88c611b2237c46308dd11c623184708ae7159c2b9421183fa0842277c5dd09dd15c62b385708397177c0e541c38bbe070a0e4c5df039113ce2ee84f289db177427644f18bba13c210ac1fd0429083e0fe820e8fd7200c3f5400d90560032391c82b0e451c3e41e870e8f7720f43dd475f907a1d7a40ac83d10311f3e41487ce8e7b20a439e47ed90661fb23fcc83310611fbe41f87ee8f9b20fc3e64793907e1e4a2e9c8410ba51eb63d688268fef1eb440a47c18f5a1f0239ac7f90e691c963fc87248feb209442247a1904a1e823a1c8250e851c2e41d870a8fe720ec40f473390761cca2e9c7f50ba51fbe3fb85d28b1f1fbc2c747f18fe6163a3f6c7ed0b1d1fae3f8858e8e271fac2c7400d8e2600327e0c62f045307fc1144fbf82d607162ef81c49f7b16b42f2c5db0bc90eb60a183ad06fd3eee0ed816f03a92c162ef8b049f2f171c7cb437787ca0dda13ac20704e93da61008f689e5b08247964fb98c4e1b7a23cc46508f111fe232847e8477081c11d447b88ca11ea23ec46508f91246233849085130824144428384120a0a143c209050d0a1610482848703082c1c04cc1841633020d7c173035d201e0ef88069e3316f478c41a780561ddc0b681a69e4f07cc7934fb7816606ea7dac17b085607627d9c6250c1d3ec62ea85fc9f5f06c42068f9c9f5b12242ce4fab81ae02a408a8fa9805605d40e94fa78386174427747e38ffa20fc3f1856d8ace15b27d2c01b02c508ae2d685db031a319c1154c4582ce31127d1c1510bf93e860dc81bb02c2056c054802a9efb121c2ce47bd82d217f23a6cf7d0f79190e2428f23094a190c3e644a38e9a128a7bacf750de53e7e29a84dc9f3b177c0b381c49f371d240c64f939f262a9a3e3c70715491ed641987c68eb31d643da844e9f332a9c3828aa29f2f1b9c1f286fe83cf079c7934f95831e1f0a2b7c5670add3e4e3818aa49f2312142534f8f831e1cda7c6c6ff0c6e1672782c16703111ede2ef84211e091cfe3db873e9f1306143e9c7490e75063e42087d2830b063c2c281848e9f1d3c2ee84f10f6e1f720f1c1e31eb51ec63a487b09f0f19543674f858f2a1fea3bfc8290efd3e0632484a687730d5c22d43b7876e166c1dc4f7f82ce17f20d4c15f02e616ec0d44f7789f203c27bac653105d01fe03f807b00553dc61b5846087f30fe43cb87a3907e1e8a7b6c56708d615b23cac8410f293a9e2358ea69eb717042f647e990821fa42c74f558aa63d2e2de85e88fb320a43ec4f41816615442704f3580de0632784c6e3078e3c22793c5590bdd3c0e05481ba9b8f15142814c878a9a17a2641c06f030d31f62d4852b0bc91d6e3db875a98cf1ffc3a4c8330e913186372860e912705a420e8c44903b176c0d885e50ff621040b3841f10391d464498750988b16b42ed81b11846071229cc0b30a72137a223cdc7088e36d261fc147031130ce0f985ec98473c540c44c1f82ce1db260ec64707821bfa609c06f09491da62ea856702ce16b42ef876895630dbc7524a818b8e06a253fc1470371253e1e085fc912721043fd481d8ea20712403c42702f607521bbc5c706ed035e0bc80d681a303440e947c5879e1f122fec5a70ace17f23cdc7b70f351ed640187b48f9307bc76447c58ace169c0b3815103121d143a38841107e1d443f181c50b9a15c23d2c6e70f3b170c33286fe8f2316fc3c6c1f50bd91dde0ae815900551dd624384c28edb177c20981b103891da62b887e3107e1d4c3a387fd0386061c07f85e487330dbc1cc476189521d363f18643907e1f122fec5710312101e3f1883f0e8d10163f1883f0ea50dde0b981a886e7031408843438db2183a19ec8030eb109f63a888410f5d08ae2d685e4842700fc109421d8b6e15ea10bc4730af505561ea85b303190486039876910761c7a004c6430c821672002c00b187e08ac62d88070456316c0aa8217067a087463b8c6d087a0024622827d058e0484630800b187e07f41a18c2306e6001420387a510761dd413b8c4f0612307407c8f4a800b07f42fa85fd00090dce1158c5b042e087463b8c6d087a09f420287908687085c19e800b187e07f4449433d842e087463b822b18b631b421e827d0f91087e401874c842f0484630800b187e0e2c63641558456316c10e8c77088a0552004c00b187e0484630821d18ee0e9413e82c703fa3d6c3ae883b0ed21e34111800906e5055613e822b18b6087463b82c7024231840058c3f03fa055460e8217188a0c5c1848c87189e19cc13b8777107a1e0c3568342842f0e9419e878510561db410f41558456316c10e8c77058e0484630800b187e07f40aa8c45074a016c19e8f610445055610b815518cd085e1158c5b058e0484630800b187e0e1c540415582aa09f41158c5b058e0484630800b187e1d84643830b189e02443ce8777107a1e0c40e4005842e00141bb476183fa1ab41a187850f0220ac41d87610f22207c4a68217000a0ddc2fe85f90d0925362f985f50d0920761158c5b058e0cf2408c7611056206c33c427d843a31dc0908c6107e231b2115c22b04f91db62f981fd0eda0892115c5f71022321c1158c84902319bc642427d843a))) (q (q (ReplayFast.packedGroup 6 0x26241f48719215526262f685ef0b7a049c044471993b2098c03683e7037620ac214840d07b633040a383e907822ef405980b1024e02140da85ef18c61c644c489db154e27cc3a389b493e71e4c329839916da27c62ea8570873310041cc49b5a03228724c4ca9f16891c666318719131229044f98bdd142619244f8498998c626244da8649166227c628f8760936b29045ff498993122d745e18c4514b5262652090ad16891c6684f8989136a1c645dd8b59188a296238cc6490de61c6428f852917a926d65b58bf1188a29a24c4c9f9136a27c450686751311318e6318c2b0b5616cc2d789f298c716842d385a313e530ae50785ad17e52ef64ec83e7165e058c00d882b0112121c5de8f1f0a662f1618c84fc977b0f9c597816300362764044848707d206ec7dc8021105602ec22882bf21220c3c28249d987d23ee4228882b13b20c4c134861f0dbd2cc65208bdc93b30f9c59781630052009c415845113b21a3c18a82691543187c30749d993b214124cbc997178228fc4cc8a110c9201bc6314997932e28345b58bbd00de0dbc61549d987ce2cbc0b18029004e20ac21482c708a20f6c660814707d2164424684870bda183c308861f04d20c1c4ec4a9f96e62fcc5508bc517b60dbc2008ea694831c045bc8a1b188a29d24ecc451081a0f0421c82bf21562a7c52089d90e022de47558aa493b310341e0870113b1290685789db9662290462289daa15f0afc5538b7b1d570dbc2008dfb1c8e39cc7558eaf1d5a0a3435f86731e652a7e54f8b73168642bc5504a9f968a42b454f8b71215f10041b78dfb1ce60a9475650ad96ea2f1c551836f0c92100475550aba14e2caa854cda11b4a0e2c6c5501b8e0229d2415c82b165f01240dd482b88a20f9c1ed83e902c6006c0108027005204fc14484371056074a51fcb4106de2dba415c1bb10561b7c05986030c4e187c31280ef047609a426e8533203520ae36f86030c4e187c11d82bf04d220ac05d49d993b228fc6228b2e9b3336841648d98a14f2c943808b28a14b05a478450a382d20622850c46b0add427e3718b40a13b1b8c4ee509b8a8217ba84cc35b0589425e0ea81bb02ea42560248162a12715342f747ab8f561e0a848c30d057d423e243853d098511de23b8161043942367aa854d1fed1e961ef87a4a1171d4483650898b86199425d508780220222842c42508b5420e2d184d2a103025c015507f8666044283ec5410d1a1b5283dc749030d41e621283b8a0ef054483ac3c5031141ce04a8284a0e30f6c837c36708b5125624a86f2a0db17542f2506b8baa176a3b4ca9103ea1da2834c151150d419e2358ed4a0cb108406181c8a0b710740d887fb01e63efa82ac41f038d1da65488aa3153a26e482a905b151e2a1c0d881510ed11ede07987b6a0c7012c7ac50618cba198c307505f869e116a80fc0c5203e13c282ec66b0dfd416e0ef8a1ea0b303140855057818a070a82ac1f112a52a6e82a89b50b5a2a6a82ac5a70b4226da829c7c10ecd414607181d2a09f01048084fd3818a3f7226cc56d1fa61362826c5d91e463f4c2b65023a046070a23cc62508f1412e33485530985412631b8f0aa08f121c27e469586221a52822c4c70ba5410e2a886d6a083013423d47e388d617542d0851d0fc6179281fc04d207b189423f503b890a2a5281cc5c70cce0fb437f40d981b200aa81bc0e101ca00aa1bac06706e93ff62428ffca06b14dc26e50338ea21792818c3ed01020692068c16f01a2035c3bb46618cc2183a817c5c707da06aa816c629090140ae0859029813206f2813c6d918c140962b786530ffa1792811c58b09dd135623484d4a04310740d88fbe834f05c40d3501f8ba2070a80ec4870ac11d3e0b380c50e9e062280dc05d011202dc02181b68ec311ac2ec87610add40660b483c50315405e026847ca02b059c06281871fcf1d247f3501381ce074a808c09301753f8629e8fe09f93154c7e4500f890a03148078fe69e1b3c342b8500f8f6a129a806c5bd0bd9402e23481470af540262c5818ca00f08cc3748644a00b1b9c37f5003808e0222800c09909c53ffe02e80889ffb03144184ffb8fb21d5a7fcca8509813fde27084dd009a11fa7fac40703093fce2c78f2f094d3fc640a880e9fdf010c0444fed846619127f5c04109bd3fa605684de9fcf1d543eb88309fcb1c2c3ae4fe3808202ec00c80889fc3121c27f4fdf82d20f340c64fdd890a13ba41dc04708f505f60be883a9fb716fc2f44fd98b2217a27ebc6690dad3f5607981c289a711ac2b784d31fa71f3c3f24fa981ae046c05480af1f51128e2ec846b094615ba276c6ad09d93f462da85ec9f9f16fc6194fcd82ea00aa7e5c59503a53f262de85f09f8f189423e4fc58bca1ff47e1c6530ae10d1e61e880b068d3eae26384ee9f4f17442774f658c2e30f27afc17502893d4e310847c9e1b101c0c3423184623d7a63ec5b50bd112a637884a8966b014c3148f58952b131c2764a858b2e1bfa26ac09909a9002600486e7047529e6203856e908b08b41db4841890e12ea41fc043008e15ea41ec0630b3920ee0bb802a9067134c276818f0f9520c62ee8fa6905707747d547198b621c6240ec5ad10391f162ef87c487af18b41eb482987862cd22edc5db18f9084e30e8212904f184c5424825856e29e240fc2091529) (ReplayFast.packedGroup 6 0x173c58e4b5d86ce410c5acc6571687197c30740858fda2c942eb8399163e16ac1f48b430bca42ac292850b0a3a25ac58e8b110b6e19a4042908e96871ef43fd80f320422bfa59fc5490dad2c7e1f48b2a8fdb07d458f45cf8eae1f643aa85df018a12143f685cf09dd2cc62d98188963f3f441cc4b1b845e191210bc5b7042d2c5e0a2802a961f30a424f8db695fb1fe43794af5809201342bd4a6f812603ba520c64d0e331fdc3b3439987ce1c641cc89d292d307c40dc43998e3229041cc8b2492930fd46cf47db8b2a1664260439987d20e6438c87db07b62bd458f85d502d216b41e08a3d15fa28d420e81b11f7e1d4c3aa80f30ca61d243fd818d20da15b4283806d08d2127458784bf0cd22c9c291852f0a2e2c5c4b4853916351f6e38c8b2112921f6c0b486e30baa16b438c8399078228f45988aff146e25ac81087530eaa03cc32987f90e921fec2b686f3031a41b42ed84690c8e01b428384bf162125262298948929f012c0df47db8e321ef61ed8af68e330f0438c894f0baa1f6c0a887bd0e320f041ed8399129e1f6c0a887eb147a290a3edc3e70fb60e641ed8a3d14dd2cc61b28b2e94df27744d9899713c1299e05881be929f0f6c3ed8399147a2dbc5a0899714d51f6e1f48bfb0e320fa41f383db143a2d240b481510baa253a38cca4107320fa41f383db07821c645a18a1517e605442d38a3d14de1f6c5b9482da0a611b219ec41d02d620b40d88799067a072a38cca4107320f9c1ed871913ae28f44d6899713bd1c66520839907ce0f6c598871914ce28f60ef81b882eb05d40ea471982a212641e08b3f16b206243a287950372077c51e8a470e323c225acc16502d228f40ef81d4967f114c0dc4b3187ce290424c83db078207040b38b3102a217f40c485cd0e8a03cc38c8f9c96632cfc4cb8b68965f07c422f4af38c9a01cc556c72510252a7e27c856094d3142c52dc4c709e129663808a1a948307d44a44997905a265c8104a3f8b7a412a515c1791f990fe61b7841d07f220b2506c38b1ae9282e2ee84851fe527e62d28f750ae1276e2a785ee936b01b425e482d82d620b24cbc33d0f3125261cc81b889b3176423584d8905b107478447db836210740b58c231f7d1e6e188828487330f9c1f484390732115c0d9889312920b143b482870f6d1c66416879b0fb6175438c87bd13651c6620e816b0e322782416cb4113ba290c3f58b448f371e6c5ba47b78f6e265c4168e41055a33324cbc28d05460a846694949874e086c36f482d852a0a5c67047b78f6e37cc65c829b1bc11ede3db8cb7054e379a415c28d054a0a8472d47f1852a0a6474447b785220a3c65e44d3827e05fa24ac00f1f490e9e0278f4287330f9c1ed83e907820e6484b87f10bda117c2c8859f0b7a0d6c1b2836704ba097c1a78b2f11260a142f78507212e33040a38163003603ac0dd80bb1cfa125438d84d3074d1c6e5a484ed157e107451644ed8842106c52444958d2e28343db89b5092a20ac416836f09da1924517841b1d6513b65158949135e01bc38d4495966629244cb85df02d6125427649b594ba2ce45af882d86de10746e047b793a62bfc51b8b210bbe06c40b38189092a1d1455687b715e520ae5a08a4113b91fc63f883e711260d6c1a7828507820f6c1f4814706ce20ac128882c912700440108162905b0f6c660882d214e1c048548aa515d609cc5bc482d905a2dd2417c36f1b8120b65738aa3164a09cc854482b980229645a447f18732117a3f5c5d51efd1f6e5a08b6f14d6224c508479b883a29c224cc5ab13f112562b384950fc21f9c32987e90e3a20bc0c584990de51c667d88b748b07059c6118f9c87330e64415845107ce0fa42c187190cbe1b7a38cc7190086058c00d80890376049c36b45838cd2160c38cc6cf062a3ee413445839fae155c2a4866904ae010c0b18021037602ec15f830f0d9d15fe02884808ae701bc11544d38b12160c50e8bef09a62f2a1ccc82b0852114420683e707b6051c1f483c10e3226d42f685ef0b3e16f41cc8a1d074e16242838c0317f62fbc5e584d30a9e125c5f144d394ee276c4d144978bb2131c25186b109a50e9e5a48a5b14ee2cac5bd8bfb17de2f2c2ef836f0ace121424b83a6873317bc0a38a0d073213b650889dd0ace286c4fa89b3141219242ef816b090a20b224bc79b0fe10e660a385ef141a141c6608399168205a45908b6f17f22f0451f8a6b17ce3c242ef84850f321f6c3f585cf09da30121ccc1470bde28345208169073205a450584950ca620bc379864916523c245bc44958ace15fc2b9849703161d1438e87e91072125224bc497093e20b2505c5670f2e1e64329821f0afe15cc0c584970fd50e665888b5f06de3c243cb87930ca60e641cd89f3152608345058bb29483159c5a38b39167a290c24286490bba059c416c7e9105a1bca506c5070b121b8c84f909d167a290c5a38b390c92128c59d854f12da276e0379014936b20ac2148451081a0f9c0a383e907b60f044da8a0d1482276c52cca5916f5296e0b581691361296653b889314392836600814707822d144fc8a7117ea2dd40b5836f1e121e5c3c9865307320e6c4f98aa3041a2f74505c0b9058927e62d285b3141527ce2ec857093b318dc31a859c936b0fa48554989978a13fa38cc3e7165e058c00d81bb13b2)) (q (ReplayFast.packedGroup 6 0x6e484a81baa29737dc3f88e449a47350c68a82951a453ad605581ba9c97392c7308eb507ea3b42725d14b1cb60fc4725514b87ee0fcc756514988ce16728a3cfc71f99069e2ca81a6a28b05b40a251438416081c1de4e7b882639ea8a0c4c3097a188424040798ace17643f7407780ee000403c47618a3e19243b0513f8d1a411a43cc8cd11961dda43bc87710f200aa89ec5910be144ee0a884a2a27305ec21581d4a1431764850417982f204fc0154e7b881e290a262c4c51cf50fe60d883f89f5304ac7d440d183ba03423b0c5a30ec1128e2d184a2a26316cc8984bb7975a2eda829c51720a53dd62ea8f748fe30a343f84c2b893230aa832c16b20c93f7e2d98fdea1ef189487b419380be064a109c1fd042520961048824900700e4401513782a216b42ea85710fc203cc7ce50258b42175481251358b6a15ea899c1ef1eb5035e0ee80d69e57076c0dc44ad83e63caa248c063095a1242419c4c7106544c637183cd0de541fe037907e888f131c82c443d888e10ec21e8db0a25f3afc67384d11d7144a605882c09ee307c40dd81f11ee244a4896c60d0c121814895c10d126d44a62f7812d08c1449e7358e95051e3b7a884c1f108ca3f3430286df0b8e25a4230845d06aa44240dd8125035a05bc21b512583da3d6a891c4651f3d448623280b309c53bee77c8e930d463bea88fc6930a09447630286dea237155c04145c588ca119c2e284c0a233119c37e86f70b39445e1a59084a22b19a436751138aa2440a888c36708c1443e1068c05055e3f12886c52109b1442e76382be9e0f171423284670cd23c1a883ce831a7a0b3472a490f8a6e440a47fc5071d46440c487850b0a3a23fa487c90f0a2223f2881c46509b93f362dd8fcc8107119423380830b8a12f2844c8fb0e0a24ea833c46509c53f0e28490669d47119423390889c1306c46ba410d9c121c1c307910311f63a8c0dc860f0d36005c0148147127622f436d892902c616842ea83eb0b8e11742308327220a06ec04c91070d2644241bf84371c0605bc35581d3035a02f408c806d10ca04347e18738a2130fac37381731f2e06bc7b9824f0779441e45e802908ce0c0c212835508520c041bf88cd10ca239c447850506de342448f4eaf8b8e119c37381730b393a8e30788fb0c1e07c40f6893b117a1b6c49485d510ca21c429781511ee935d66ba81c49a1303146844e09925e183a701ce031d4638241c58ec09d470e1c1c28e149c07380c75183911d5d44161ad8f58a2071c04497510191d611ac47650ff923624342358928a1fb0a9414c82b11cee3934673881f812a207a87dc54321f307cc2f748418a7a210287bc57908fd198632d8660a1eb18cc307479b812e1e6a879c00f003202ea878c979171614845c150ef8d16183a876c433045a0ef2875c31504d935c602d8d70906b07fc41a50e98e32192a873d0df042943963828b74a1c72bec11150e183623e7286fc7250ec9437627587330199436e4a5841312e1430e8618a56a1b319c413c50d795da435657590d38e022b9a561c0b10375255e56180c512ad4346337867aa19f03dc04e50cd81ee015c03850cb81f22242864c6a9067d431e57d90ba970316a45c050c580b242e2861c41d16ad43061d1822484530164114421195f6084285fc6a9217b18b432650bb80b60bb485cc631044d42de04980eca16b016c3178226a167025c14450b18ff641b62d0906ca15f1c8c3c250ad844e42a6326909f8fee1dca84ec05d01d9425e01b820e89a7171c37f41938326134a848c03908da09ec04f508f806630f2845c4b31ea137e633982cf06821eac13c489180b637e2050c341112202826fcc62f1ae30b4c1a08f61044d355e6ab8d71072e37e26abc38d0716355a82cc4850a2213ba5e7c6830a2e13c25dbcbb7176214445e74bad8a462eb2829c50d0a262eba5d6c5170a522eb25dbc50b0a3a2eda825c689091a13f2821c50f20b113662d184d8a03302e40de501599c237cc1588e889d8f0a0c144809505893b160238621096e11f273dcec71cf61ad47624ff386c20d2c3494fcd82be15ea597c36b165d30167e68c0519a60a6465e4c05853e30127e6ccf51c260a5c72d4fc59f8a0a6c1568df09f8b336c14a8cc69f7f0a7c76f4fb1823204b427f4fa59f4a3ec4730829b19f13ec614e82b319a93e967688e53053e33b27bfc6b10c2619da7bac5a11f893ace1b3839908b53aae3788ce69d4f1cfc4024d758b42422a631c38f1ac9308e29a85e8980b0ac46f34a21883a106c5104aaf85f20a0a4decaaf04e62be24ddc9bd079a0f1c4dd49bd937a0f4c55443758c7e0dd25f8c6350dd524f649e85250a5e27f249ec9410a4624f25eac4bb04c612f258fc1df037502161f389d3010a28dc45d88bd163d2db634486ce963f2db458f4bc589e22ef62e585e496db0f6c1cc87ed164a2bdc0b48701177a114c228842915662ca436e860f0cae1b5c36785070d021a2431d863d163a16b41e08b6d147a06ec4b5814702c2056c2bb80c7031216743a28179031e00ac52d80ad16312ef63f683e921560d9c5ddc1df08bd2dce334908e96db035c7d04b698aba2d7636b84f90d9d1ef602780530af5021604287ed164a2c7c3de8b19117622f40b586e30b560e641f490ab06ce2d744b586dd0c1e2bfc32b9021167e1b5c58885070a6e) (q (ReplayFast.packedGroup 6 0x144426e898708d2085c4cc85670ada1f8407985d309d2070a190c16712e206c42d58a5b017a03244b0832113323dd40a8896a86430d5c43088650dba25ac8778997064210944b64a5b83861d5c07987d90ff6179483685cb1332416410b898680f3059c0d8886110ca177c2eb84c70a16179440e87fb0ffa25840798a9500f20d5c81081c31f3a1a044cc896d017a103419182390ff31b74307459383da16ac28c80c50b2627840b387f9241a026489881c30b9a17442f287fb031e0d9c80f90590d022d7c2a486d28ff316ac0b380c50a322d942eb85e50ff603cc0c783671ffa296c5af86812229164e06281ed0362164c7f6920d01321fe490891318a3216ac3ab8bc524161cf4340810f064e46d23fcc1b1018a1fe481081c302ce27723fcc5190b561d543ab80f3178a1fe43ec873d0ff61a0408785e5064e172c36986cf20b215243238b39226227d27f6c5ab0362480c06285191402246c48c816703861d5c0798bc50fb21fec34085e520da172c5eb84ef20b2120c5d98b190cd21b744cb860f1fda2cea2c9c1ed0362031428c85ab0dda481c2c986e9241a02649059211838e483e2069070a41714643ab80f3178a1f6439e87fb0d02043c2f283270b964164905520d89c21524904520b8da61b3c2a4861f121a242c30745938b261bac5f8863b0d9e1b341938549241202640d984db021e15ec39b873d01e62004810906d168148268fc81bca40f16ac0d89203018a1464500891b1232059c0e180f30ff641b45eb86dd1632183c4cb86e91675480e28c85d70bca1fec079818f240548162e685e4a407131c811c0c52045137e23982170366137a178c32b04e60bc2900c7fb1f792f163ab80f30fb21fec5e25055818641527ebc12b02521b5a26acb53132e2c0a09bc13703e21c1459b8b07132e2d5a09bc1f1026e1c143808b911e822ea21acc1510fd504de0f881eb0e0a27bc0b387050e022ea42eb85ab16ae06c49008ac706b23f5c09b8b870a3a17943fd80f3031e07140e1840d017a08b419186810d1a40ec5cd41378e0a1c045d4835902ce175c2d5855724062e6c58384c70a160f4c2f2822b0ff61ff43ff806d01e61f343a481c31e0a02f40a3813709aa08727ebc70517423f5c5c3851d08d640940a88b069faf1c143808fd71751480e24380dea4031c145ab87011752175c40e851d1fae2e1a79bc0991e6d3f5e1b485571fad45461e9915081a7034c3bb48c98a4623228ffc0bd20a904e604c8138a3fb444c47a51fb853236928fcc4e321ef014487b4ab5882e2ad28fbc3ff08062bfa8fac7ad0ee51246248859c9043205441047518ea2438209cc135027202f428384eea3e7104c5af443b887611046d951f1817a3c7a8f7c43d1b95371e312848081bf037c3468dc6a3db121428484a4a3d71f743ad81c2a3d3107c5634f1782ce3c5c0e151e789b641028f2cc7b022143b687683ba956b106455a51e380ce03aa687c0c51a1d40ee284903aa3c311cc7e651df892a3fba8eec3d50b0544f689e84fca3b714d42f851d9817206ea8ebc5570dad271e1e583d107aa271a7fdc4851ff5475623591d2a383131c8e051d38b4a17642b651919f9a451c0af9190a3a31ba47d64ffb818a131c7fd51cf857203628e6c17307c206aa4dfc0c3018a26fa8e5c54118f91cb653d872c8947121425147d1845a09a226bc52701361f4426b51c98d1a14027fdc1c91ff647028e3c50f1e454716197810ea3873b542688cf0a383143c27751bf8a42131c7e944bd8b7a121c29d84bc9303119c4c051bd8a822a628ddc52102251f46087873f0fa12bc61e983cd15e146e639b810ea36f16d457a918ea36b195c3674faf81e63eba8d9c419158146c6055817c89af149c04d867509ad161e2ef84c7018a143c8a981c30b0e1fbc3a951af898e01e28d6c83500b204828d5c0c503863fec52d5129816241ca6bcc36322512a56263818f0ba6161c54a4d579aae381474f838f1af146a631f826ca34f18243759148a34b181c305866ca3471814304866c93b32764336511f8c12119c88f457f8c0615fa8d0c00f0175467e049919d80ba03aa0d2c15f1f9a07b41f381a5010e011c8a3519b87320d948ca519987320d6c230502d80a640b28cbc47b208201440df519583ea11823e9c7d30221464e04980eaa32301340de518f9f8e44d28c6c4b3107e11f28c5c48b0845462610282090579461e5ba841d1689275e4cb89d69ce339dc1c68e70a30b164c8c1c59507793d4e2588f52a3030d842304dc99b9235440c18c3482ef0edc1df8177070145fe15b80d8a2fb18940268480a2f7059c82b51798b6e2dca1cdc7930735036604a80ba81ab035406c5177846609b28bacb75083e2b9a8b9c62920c545c61b086d2a2df107c870516d86c2116a8b0c9e122c2107c4e25161928627848b089c4a2d7030c195810ea2d30d5c22f516787820ee289fc53d227d23262858b9682f307540eb809302f1231e46388c900554076260901d097d45962808505090e15928b1c51d130945860d8915f8186071a815c147030640aa8aec3d31645456e295806f0bae08aa8acc41708262cca73dce7b1491455e3418a5aa2ab003c00880ea8eeb16f429d8774a2a7131c06281c31ff613ba8a8c5d91f45453e0ad816100550556209816721c23c540aa514d943e2a640628952a12b) (ReplayFast.packedGroup 6 0x6c490b81c30e9203143ff8bb920d62f9a2e9c0790ba61b6c50e45d38ba207042f080f503f601e42d685d30db624e449d8bcb0b26484411b8bee8ba7059c2a4921509be24e49088f150ba5240648189011592183c1ab90ef1f0d16a62d482368ba711cc23b82170b6e3fa40a3815b130226d40c342378a56031411b45d18382178407a81fb00f2278447388e316f616b490c8b5f0b8647145bc852f0db62dbc83685d116ce3c7c2438533017a417c2e951c58b8615248e28342a43327842d6816700f22dec295806f0db62dbc83687ff0e92061c0a88afe967301bc59c891d159d4456297852b1791417e03691148ba31fec0b385d1158247fc20683e920bd485e0d881670b5a070c0628bb917ce01bc0c3815116392a162c88a84a42b16e42a4866508e612ec2cb83e90dfd483e1ef9078a3e348448f8920ea42348445f75213a0422d22908c0c5241f06c40e181671439482e4be87071341481e31f8692a163481c2978b9b21622e82903cb97173e47ae28c90b1a3fe42c28f0cbfb23c22f2a278c0c523d613c211bc485046d47fe28c8af086b30f141ac51d582a23dd283dc7ff02a241ea418c519018a16a42ed84850ff608dc0c78830a39b14645f651c98bb614645dc51c58caa1b9437f84570dad46d633386fe997b0aac65e51798dca1bfa8b3c029002e058a898c22f04d934ae32c86fe8ba3063c07980c9038617445e74c97992e040c69551158cd6130a853cf1f060a04da7eac7370b9a3f522e9c167100a1cfc3ff87490ba60632837c62509b93e9e00f802508ce03ac27f4af1831e03cc06289f18392071c2c58fa693ab059c0e449c98b5627c21e3caf113920f1c4ea50598c761baa82ac0c3238940ae02591ce8ae716ac2b94b2d883e2cb2694c32f018634a280fc48d0c1d3fce0cc826c96ff14645bf49739fe625cc2978b849fe714ac294897a9fdb152426e4fdf8baa15b25dec66909752dae042906e95c3123432244df8a66137a54ac1471ee9296e3dd880e8bbf03142ef481d846605da2efd01f0b1613ca2e9d02b030d0bc60d89054826f14cc82340798e021c1403c8ba900f207b43808a1b02ce04dc4d085d316f206c417885070a4a14ac5f08bc912323c7c24384df208e2a9405e868103861d5c3bf839906422bac4c4830508b50bc6380807916f207b450d85df168e0bc45f085d7103a247457542f180f21c040f6813713422de42ef8b470ba61c1448c82f1123b10941ed905e85e32de40d88a1b02ce2bac061841f038635d43ab873d0efe0bc248cc0b909c214cc90442f195d6286c55282f106562f24430c06f0221177e2f08997214d0bc629984df208e2dac57087690d020bc22e9c1ed00f204dc3808a1b13422fb42e981b116f1174e062851902ce16ac90181c317c21d5407982370e921fec242906d17922fe410b8b29028e15ce1e98f0489d3175c40e40798e0a04dc03c897d11f21bb484484e91736164c5c885250e0a01e42748b9b16ae04dc0e085e103f616ac5c885d70bca1fec3fe80f30ca615cc5c38b91232247545d04573836244fc7f091ff158d13a6382807916ae06c409b897d038217840fd85ab0a3203149018b91241a026405680b903660a1c2b990210386071c59b858b081a107c56384e90ff620140c7873f09e6043c3408327045a0c72274c5190e0a41b45d08fcd08e611a42748b868ae703cc11b87fb090a41b45c38217174113a624285190e0a16ac2f2906d0b962e8482c85bb0fae1ed4252806d239908de3ab80f30fb21fec5de84ee80f304dc03c823710ca21844ca859303da04dc11b894302ce01e44ca897110c221942d5898f0bae15cc283904b0c1e1b7427445738bca1fec079902121c2483c4b644e992d645444cc423780f207b411b89e111c6239c5b3859302ce2d9c2d58b650bae14942f287fb0ffe03cc3a484e9166641c420684250392030c56044e99fbe41940378ac1227e2d7a11bc07903da16ac0d884e9241a026405b80ad017206cc14385d302ce08dc28385e30a56137423486250ae615a42b6847f0fc21f9c079871d03863e7405e80ff018610347f0818d22ce2b7a2b9d1030ae6412c307890b042e249a2e9ca0910e221bc2c9c537206a412c7d942378362164c05e80c30bbe247448f8adf06ae174c8108f9d167a10340be83b906360eac11b8b168ba703cc3fd906d0ba5177e4878537206a412c8e486251156183a2e9cbe7123a247c56f86dd0c1e0d9c87791b48b27059c0e1875701e61cf43fd810f021641b4193806f0ae6243c29b90350da61b5c312868d21ea226419588aa8ae72ee410b8be689d315cc28385250a562f4c500891b12322ecc82584e9208e183c54b861f1fe61b5a2b9c593017a030c2b98a0910e221bc4e283570d1a1414246860f0c3e1b3a2b9c1b102ce174c8108f9d081a177c2eb9071167a2ae47f083b916720f042b945dfa0e22cea2e9c5ab0eaa03cc3a487fb0bca175c5e98fe116322ecc1e98f348b2706c42d585931402175c2f287fb01e640840e3920f13b9164e2d58167038603cc3fd85e520da175c5eb8bd316320f4c78b806d00de45e45d944e989d202f40618f1d0d1a2b62274c1670362070c3ab877f06ce19a436a86810d1a2b64190c41f05e101e60f681370b56177c2c98971128606c40b38079131e483405680b903660a1c19085070bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ff636084a113093fa65d58c030e0e30027efcba91f931c0c3828bfe9f2f42bc03b4f79a1be084a19ecb23067a2dc22fccea7021d080e1388f79045217e41014f87812e0a12704c1f31fa105e60d98178979f3eec0ef8a3d02ea2f3a65cc057005e03dc0394b3d8c2618bc25086b30c99231e30a883508da1eec3b548978c3a1d7c3dd8b3d0429225604b830d051121e602e8089002203ba151c2a31971209621781d482bb3e1c0ae41af82d638220aec1ed07d611841ad81ed07d6118436c81b902ba11740dd88251ee605642e39133112a06bc403816f0852074c0d6809300ba09840e386e5118e043443c88ab1176225c47148c7918e3e5c46f88db06853e5e7cb8343114e225c45b4f97915222e444bc27308020dbc72341af87d61174230834f035d22560f683eb08c21b640dc815d220a3dcc0dd845d112a06bc1818425150e2a3c5528a8b1c060dbc34f8dc2835f06bc21b48958b8e0fac0f6913302de074c0d6805d012609840e386e5112a22640864895912a225c3bb4f8783da20c20d4c1ed07ba06a2663cb1f2022074a247c4fd0a02123c0754cbd80b60b4c11342a3997a331c15082a319e9331e65e8ce5055a405265ec2af05620a946704cb9998e32f465c82b3202932f61548cbc998f37dc66382a71c25271e21c89c713d93df60ee8ac2869b0d3487786ce9e3f063c07990229e2b17742eb90449e1b14b483f48618a56218273dc525206641925f3c08507dd2f3e84a8b1f02c205e25e2c1e11f912d063fd8584967f07840ea4b3d82a211ba564c02f0c2613444c0c49f08d920c61f491108f5f03d44b98b830a5a2e8a0e3c3eb09a506be0d782611f2d061e0d88413038d044e08981c301ea01e40e0818703da1ebc36d8831174241b42978ba8906314dc582904b0c0e005481a847f227e20c23d7c1ed1755044e0c381ed0f5e1fec079898120422b242e388050e7e1ff432981c301ea1b6c48c8a91160a2cdc0b983e5167a25cc0894b3d8dce3df2089cba906722e847ba85d3028e11a40d5806d2002044a582c90f0b252b2645f858182e61b9c2c04981830e07b45ab47af830e07b42f1c0791755070e4c08187038614645648bc51682178c20981b10a5e14ac28c8b3d23922fb4582866501e62cfc58e87af064e0ff41e1844e978b26040c381c30a3214ac29787fb01e62f148108b3d97722fb459e86651f2d2f160e18b418a322d9a564c1ed173516061f29142838726040e1858120da1b6c5f34581830e07b40e189810ff603cc2c0902117362cf43838f970cce2fb22c0c1c316cd12465b384131735070e0c381ed1302031436d81c320da2dbc24885850b5216043408bc1159242c459cc70717f12b262a486650d99070e0628981030e07b43fd80f315e2103456481b120420bc420981c3166e2b1c0b286e707ca2ce2564c7fb15e2061c0f68ac923662d5a564c7fb030e07b4578898115920f94373840d02e62ce611683be8923104c20e8ba109222cda2c2c1c9038e161490245df831e03cc2ef449187ca1b9c2068173077e171c7e6815f035608cc2484ac9a2b22d5a2c0c757178a1f642c084f29303061c03c8b7b159214644c04ac980f22fba4c0c07903da2b244c087fb20da16a48f04981818a06c44c081c695932bc44c0c413175520c678f85331f4e0d0c00e802301d51dfe1cc83ee8e5314348ab4643a2b239ea2e9c5a11fbd144e2d190a087070ed418383830511125e28984968b9f14542e745d18a2a3ff226fc5a71e190c862848642846f178489642178e521bfa0c3c1c10bc203d40fd80790ba2174c0c38a1d143614bc10b80f30ff641b436d8a10842f03d48109161123a27720c3c5d30ba207042f080f503f610e40c382170db608dc3ab80f30efe1fec26f8f1f026e246405e879b0d021da419088310a5e2bac853831912030fa422d48318a6604dc78f906d17f22b8c19c90a706323a3c72183f31d09137e26f852f2399137e07987fb0eae1f642d6906d1f7a2fe45f385cb018a2f145e786ad0d4a1a7c571866b069e3a6211bc16703620bc481081c3017a031478f8b3d123a2b7a10bc1870382178407a81fb0b5a174c2e88079180614bc8f887550eae03cc3a487d90ff641b47de8bfb0b96085c26f814717de2cac78280c5179e0f14576891d1691061e0e085e101ea07ec2d681670ba6174421c911510621b6c4c087550eae03cc3a4873d0ff641b45e08bf900de08dc0c38be7028e246448087689303445436d82f12042438459c840d13020f7c4da86e70bc21b648ea817717f2249c5718239021926d648e8ab2930316b40b38b4115ee41ec836483180f22f2c03785d3180644540e085e101ea07ec2d681670ba220c43aa8757046e1d2439e8bef030e24640a38aa712030ce4814811290630bc4909891d15d9174e2e881b10382178407a81fb00f2174c4188a1d10e221bc50885a10b26471450489f5018a08dc0e3902122c210344ee83df077120c62e985d10382178407a81fb087201e42d6920d036602e405b8769106215247f6910308d2240433287a5238a2cfc1be8f431176232c22b83c51aad24065fd89b5080a3f7a418d20d016e02642d6816710621b6423f903509ba2604283875701e61cf43fd916b20da240411b8be6906301e449c893b17f62f2c2c985d510622fba4dac2f1242244fc576498182ce) (ReplayFast.packedGroup 6 0x26e410fc1691e121e6410f8c3f1479376e5538aa50e022a8a3e9c06f0fa63cd26e4cddb1bb2372489983ee9b93376c5488dd91b3a0f041f083b107662a9c38189b915223724794848318fa141c5528f55239615642a68a931532254c54b832f00de031c26381111f1e13ba6e4ca9d202e2a1c0a88aa51eaa15642a68a9312a6372454b5017952217bc543840d0f8a3cf60f08a1e9bb72a447cc8dd987d20f8c6ce82c7085d37260378ff49b87175c2f24d9d9b3a0fa41f18dc31d9207842184dc39b3a0fa453e8aa315221c1c552866706a61b3c44c889b0d160d0a6d6c1511b571b6c54e4d9d94fa36745538dab1f322a426d5c08507b610a46d4ca8b143e265c5474d9d9b4636745484da38732114c7e84d9d881a10e489983ef08562a1c55389b9143e2a3c38187c502aa2a9454e8f5518fa2a4c2ac806f12a5365602b849f00e62ab4328448f891e03c26c5c4db1ea508a68af822923dd3546310901690f318bc02d82df1cc508a61148879053a0a2c61291731b99352e0c1803100e932763178c9c996718b43268cb1901a09c41708834993b193484f8f308f730a2c64e42298c3221e4149829d22be0a2c8f78c251b66012c128825304aa08f46e28c2f1ba2366c01a849f00b218bc65682df1a16024c08c80bb099226043dc87bf0f8209c440987270452193c1e68074995b18bc24f80350c32231c41a8675215132a61458b34840704f41014879a2be21e46c54ca780b23f0264ec62320c530b6317805b2159309e2598ac9a0aa022243cc28b0f670e9c3138f4320c600b402980450f6621e46138255047a09445648dad1aa237646168ddb1b923674100808f08c618bc02c80750e3e09c43858229027a0e7479e8dc295930a7c6a58da91b56368c6ca849f1592060c02c8c098f821c9c03a47b3993a1ecc65a8cb11812095411e82510c3232cc6538cad093e18bc02c818300ea1c8439387bb0fee11b433a864c984b30946578ca9053a32d28f7cd8b1b260a746c7515fa2be0abc8fd515f9b5a0a546e94caba266159244bc80f1026225c3928074986b18bc7314c27986a0a7c6134c2d9bb6127c6ec4c25984a36b414d8dd2984b0acc14f8da497bb124c0444bb397662f746d6828f1ba52f7615482931b492ece6cf8dbb053a36ca43cc87905560a7c6cf48799b5a0a446dd47b3995632d41498ca8889f457c8f891ef131e44cc5008b65089e298c382815517ba01bc7aa8bb2889f1c145ee81e123de263c9098ad9065e481450083d516ca10448068bb300de1c0c5f085ed213616542f78bd303a6141c0638879022230a4616873b0e7a09443a487b3184a2c640c28397089d484e90981e123e1484e5b29139240a28041ea86ed08722c641f7921187fa37128f7c70523de2f72902c1e323e31c145ee51ef9e4e457e3818be08f631ec422740a9882606c40545055a28e11ea809c2fd23c527c60f790ae8fab1f543a989f09ff3170c7fc4a818b861b9c1f1905c836f3fbc0448041036d16ee0378515021506ae515859c82bf057c2dd81aa8273121426381391e45038e242851509e503468998b251502057c59080e3150222f445d80d112d5038e0718a81028e14647ba40e381c62c72540ca3d150244cc7e24a8183b605bc1f68a8086ef057c79540e3917a22ec0ed816f03a6038c809877703b605bc0e980e92266076c7dd8a3d085e0ddc7e25033882e10745a942f18cd647ba0b6c16d18f6415213ec2f10a4a40ca0d3c2ab18e105b620c915e815f113c13e8c1e81530f3c0a8858280ff07d47e8407b8b8e02a405781a700f601fc3bb816d1501069e0d381aca3df170c26150a389f21a5a1dbc20b040e0eda4c0c61513012066318867305c2428a2fbc2711e9a3cc42fb8818a3c3396471a82df1a8147360ed81d29cc7089c84f864a989f398c24f8c4e982300d460851c988e613728e2c0b92419404e0b890128047007401180ee956b05bc82f4a39866a2172512c0b1050d288e55a8a25147210445114a25881e1054512427b84f60292848c49f21212ad62098ab4956f2aec513841d156d10b60b9816f085946e60a391b38b6242828b5c06f02a945a68b485c91dba1a7476f51699dc23b943598ee68fe345a441587f11c8145a66f98e130526379a0d1c1471479065e0d181970b39458616a868682f301240bc515983be11728abc42922d1116621481df08b1450e1b09194a22b15047ed51118b7e44160f085eca1bf05ec59f50d182d20f340c4508d832241be09f8162907f1534837908c887b20fc8c7443ba3de10f421d8dc4a18f0cfc3c28a7b2175258e4b18818a163132c24e846ca15f17042f84fe987ea372c1f883f71b493f7e7f48fc99f923f7c3808ba487eb0fc41fa8da69f8b2cac5838705164932de8638214980b30147e282b3053a32da6bfc6a321a100f601e803b007e35fa01ecd59007a38327bcc0351ef201ca3bdc0911ed2033439a877aa14f185c10a42038742080a3bec7730efa428e113800704f142861e490a29e6b16c479a507f8bae14947de507b81722c7a835c68d0da5419602e8a6e9a9f353c6608dbca0bf07740e94c31899215a423591971861177e06285df23713fd67fa851282a704f40a95045a02a40742b2503589121302814c025002e02ea811c023002a02ea810c625202d40562e185bf0ac9400600d802101dd)) (q (ReplayFast.packedGroup 6 0x2b646ba816b1d5e2332041c91f0a0e144428c88ff120e020c42e4c87815221c2641c0a9005221c475781db06fe233445e83c306de0fb46de40a98c1a182430280a9222204346418ad9126e23fc7ba81511179320e0549111125d304e0bd8025003e44e407781d296831b6c49149039e5e47b20e1c91f004a007c07a8519018a16a40e180ed20da3434481854912452cfe2858dc28153223c56c85a7015222f2571c5bf190d155e2ab8ea295b31b6c4944ab98db62482552c06f03112a8e2a69102953b07d459f8b1f03a610a408d8a6e9533457c8f74a978cde186c33c8f3f211d2a4e0628ade9523268453a80c517d917e62fc85e4951f2b9c2088b74941745d453849c59d4e218244cc079145d1fa63f48ba890630f4c7d147e994ea104c5bc478d82ce22623b0c45b08c204741bbc1cf061a46720f2c4db20a9068e0ef80d682b3079457240d78346035c0ac842921a9035e06b84290db62bb206bc0d70852056457540d7834610a45738ae301ae1c0457640d78852068c57380d712c214bc55985d50b4210a42138ab90bca1ffc3a4815d147a27140a3816920e9068e80681a308522b3a0d1c42903461e4457641a38852056457580d712c20ddc3c68ad9224a271403781a30ec11e36214878d224a27123c6c42708522ae4371815915d6192406b89610a5a0ddc2d1856702d201bc5058adf0a6a17ba1bbcfd108522b8a0c5c5a30316144a0acc15903d2426c0ac81e906ee074c389c5950f190dde06b84292002056489981e91fa242520cfc093234229ba0c4c48508d6131c8f68f9509dd05660ef8429158220c40c4816f239a0ddc2138a3d163e01240ac80931f72447436f86030c0e187c375802b00ba019c034859d033e09aa0c4c83108522b9c51e8147084e10a42068ab915da27142d583cd02d206243a287951e122aca2c7c6670d9d04e628484850ace176423587130fd2163c3e687c30fb204e206bc36501ad07963808aea81af035c0f2846108520e6445588ad1f412a1e21590de943f01bc55147698dce0f8c3b449c98dce199c1f186fe937307747db479388d6304a3b4c5bf23691a0e182836c8b8305bc8e6421f843e17043b48a930b7a3d5455287030f1a2a422e0c5c1150e1da410f868303c22d0450f806f02aa2a3a341c21f13922a1a2e0c68313721da4376821f0b8244942f48a910f2646f45524a87843e3f443418769226617bc4dc8a9d1532150c29a854112a62a5c552806f20d21d82341c21f22662a1c34189b8950f087c2838515168217ba341c21f0d062d047e884850ed2254c54e8f2713b62a9454b864922762a1a5a0c21f03e6254a341c769043e2a9c79e8682954f01bc2d78167201e1bc4545468380de12143b485af0d061f5c3da84a7094a1924552821f1fa22d042358a9c8d07121450f821f0bda16543b486ed167e074c05e84ef09e6131c5a0868314fa10a455346838d062a925a0c21f21262a5a553cf93152104e68f6806d02711da63b48aa695470f3c6e44a9b879e05447824a8d8b62320a545c0c50a2a12140b38fe71e69226e2de878c8397059c0618f0d039522662d8806f201d1da610f85bf220a287c899876915191f1e0e780f08ed31e4410fc7c7043e2a2c3b485c70fd6226c44c83428f8f2a2c551876902ba1f1c5484a8b9f322a443b481ed1f32376c5484a898fd60d0a2d4c0c50b5247fc5a047eb8dca195437f479983e211823b4caa30ed22a443cc8f990e0e26e454e8aa515122a1c6d687eb12a63dd483c85190b8619944208a988fd7087c4dc8a871b5a1fac50f83cf03ba484454747eb93722a1c1e787eb15392a263b48a9113721c1c5528799153a2a6c7cc821f08d22a242ea8a87079e36b4812856f0fce1c74850818915160594373879d152641e4288905f01ba2a62544c76915221e645448a1e8f331b6c7cc47698872353c3b486db1a9e077c6d5839d0f322a1a6a7cdab1bb626e45438dad150e0f1410f839d151e0dbc6a74ddb843e11841b38dda9b572a2c6d58807143d0eee1c083baa0f3254c2958a929b5736ac5514f0d98f63c326d5c21f1516427c6d58a9d0db641e453e8a8f137245bc3aa874913722a9c5438573028e01e40dc4dab9b56376a84fc4390ad21da44dc821f08ba103454781b1226e2a1a80bcf3f042539ee2eb8e7a930300d44c04ffb803e00a40bf91488f630f243d88f348a97152c2704f299c52349c16f8e40864311ac1904f178086058a6ecc1691e6937260a88ff49b5328f421b4da3833e06542ce4d9d8a7a411a663cb1f198e30fe02481b8939307d4548482982a227223bfc7ff20fd062e203818a8e8f06c478b421f843e1d1c3bf83db07c62a447c9882921be287a619c54d18f920a63bf83db07c21d1c1e08a911eaa20a42da8a88905326e40b38a911526070464385e91866141c2a089531052453422287d28eff1d1c899877e881f103c558477f8efe1d1c2df9105143e1dfc1f48a8d95221b6c544c9b9150e2a7454789b78b4e02a2414c95315262a5c7fd8a988eff1d1c1f7807f0efd1e4e3818aa68e8f26dc5488f9907c60fb44dc8aa3150e2a2c5478f991b5a16b485087470f2620a24dbc21f010a0fa41ed8ddb06ce2eec3cccda9154d087e6ce8dd91b9202141f383db1b462a9c163840d078210dc3cc89b715122a342d9821e8f330f042d58a8b151e) (ReplayFast.packedGroup 6 0x3dc61868f869e2b0c3478a4f6d86123e1a41dc4b310753cfe16d834087430b541d04f3d8d4619bc268867a9e2f0b448604f15839e10ca1d0c3a10c620892398c7c10e62029a786ca5b0c993c263178cbc9e0f185c753c62f0c993a8e003809c9c8b0b54862419d833a3c5a463c49f118d390e15f821e9bb7016c17482228fbf0c343e3453188da1f7c2984dd98c6242ec6e4d1f50d0d370e2758dc1a1761dc439a80cc99cb0a3c67a4ccd99ca3704666829d19c13706159829f1c8133966728e4505363a22520c62d006612845208c3c9b7b343c5c84dad80ca03aa6d5c6030d252ec6295852f176135d600f802501d5353e2d08e7a975f168c7b643b187620ecc2ce4983975e149c2918982975f25fc2978bae9a1f113c5f14b15839e11541808432961b16140874967962a2c3429089669a1b006c01080ea9a1319847ef4ccb872a3592541c213110a3b6213cc67305c24314541827899370f8c1be4c85990a3a6c3588e9c990b1a7c3528e989153077c49e489d80de31fa424c49f19090cc619888f5113a0ccc42a4331866222a4197885c86630cc419d884888df127c23743f58126046c27c806707e93236309862d104e3fc4326477b85ce1dea55bca23156d321e0848ffc918f00d44634497890a125a416c03f1059320e01790cc982716cc8684377812e0dda21ec5b50879304630c90b090ef0a4c43b45a98bae16a2602c06d18212ef608a919e967f447c0414ae3a246020a487c90f01052ae62d991dc89af0ce426b4aa3855e43f224bc5a3092d24fe2ec9082927b3e9c04148018b5a3c122c2c7370e7a03cc4008584924b1c0c583491f85462446162821e8e2f111438b48038c2e00ec520820e8e9b185426888030d6a1d3433f482d8c3a20b410948ff885e068c21b488b800e000c8718c3c910b186c61e4877859a024486c46e38a16264236ac93d127e284c29389fa8bbb186c84744ef89de0b541698c9a89df332c16d8c8c87e30c4485941f7867e3d8411241c383ee070a041c08311cd0f762e184c083f3077c84a41c38ab242ba041c0831115035e0fc8fd0810713bc04180d702d70d9c09cc7ed2329035e49780830272035c277891f0b5601e40b5821f10e213bc012891f02d60a1c11484ef0382247c012801f0386246c88980ed1a1e21920e1c1b124062cfc43287fb1f5e2cba0b5c361110a2b0c22f891b10ca10341dd4083a25a13bc041807f223904e609c9133225904e606b84ef123e070c09c83dd2212219209cc3f10b5607b42328fcd0bba24a446688650dc605ac889911b06d6246c09c890c87e3449449741c389de4494497801f01ae070401280f501da1a6c2328fcd036213bc48f85ab2406070c06281ed00520e0468483f11a15070e48f8519038247fc3fd906d0386244206bc88f124a23fc27781df123e00943049157163e0a2434c887722062a8c5978f7d1ee20dac06b821f0daa09cc12c8aa5125e142c48d4aa59cae390c1508dec9547440c8b8902890ef182427781df22ae1a640128289163e119443b8aa31fda40a41b08461057e09643674aa389de00940ef9157051228f447f855d110a0e9c54eca99043d21de43b8b1e91ff13bc0ef801f11fd2496277801f225a07d444788ff8bda17bc2ca8a9c910708dc4954877802e009430283651ee23df451280851eb2087c20087f089df220c2778ab910ee24ba445c083127513be2778883926e020c49d88598e0623ea277c8fb15c624347938aa311fe020c48f84ef11160f5442c85091249216642c8a8b110524964328485109e223a445c485122e217c4458509109d13be2d88083123e078460991050bde3f442ca850703a602f4277891710be2a9449244ef890a2ef427784c712352ef61ea87d70e9221946ec88cc95c7020c56ccad911f61c144974ad9a11224b255cc08321112ad61d39134910b119405c84e290ef119423385bd0aa62ef2427c1b102ce454a279c5c307d241721fac31701dd05ce6e583f51b81020e48f84f302e6020c438892f0a3222f48ea8ad88fdf06c48bd408390ca020c1f48f708fab07c456145c5821a248a041c08311f516a62ec8ab88b0f087c288d10f1809111e08688b882e705740b9844709e6020c48f860d004a1824302801f10aa144443f816f239a3eec0778301063204342c788f48a2323c428c8465036205ac20e8d751f9a23b20b9c08302e63abc4604173888e13cc0b98eaf0a2115f6043866b0b89144630686090c0a23144278511123e1464206801700520094304801f0cce3c1c1b388c30b5221dc21486990d9d05ce0b988cc8777175c26385190bba06c406287d5240615f43f7417387d600a40b986e7077514460868b46888f13cc041891f0a22111a2b3c6db110914461f59108888f183430486050a2223c436d88ed0c1a1824302810d23fa23ac88084470fc2174a223c6db11da159c0c78447017a2ad443f81b11e291446474911b021a23d2279d133010613cc3c8911110fd13ce041891f09e61e4443385111f9e2152288c6db11da17640d881670b0d13ce0d88083123e14440628c8315c61e4443388f502ce146c82b87570fb21cf478c84f28a23320c2df87910a222152641c79111d513ce474848500de13cc3568110815317748d740838152020c47fd13310e114462a785e8810724bc641888f190e104c0d887070106))) (q (q (ReplayFast.packedGroup 6 0x46f668591bd1b65477607e91bca39b351454b8d42a35f00cc76c8eb91d0634f430d844d235d47060d98d6ca37b084c3af87830c3a00cc79f8347236b113476051af81fa0d1a8d6cf9306123b1a213c42708b54686182919f8d92428a8b9c2f922e5027e01780f7013d3c367868980a337015c07f80cca2f712846595173856e41ca236c80d101e09c43dd8227000211b252dca5b217d027e85d872d013d45c63138ce4a2df0c640e78bbca2c712c47a851618c2e18bc783880d101e09c43af822722bf000461e51538ece1fdc85e482d899620b2294c529176314945d846e38dc6262a8a6c2c90c5e19343fb877c96d3046c5b48564a19f39148fa90e29e7f03f479f50bd8d3a42f2556ccb9155a1932848c2b51e593e9e15a879a8e6317dc3ae821284f700e413d846c855700e415584d10e623e9a294c5290a46458a4bfc61309a24242294c98b0a5225fa829c08d219d26c61d18fc0934f269c4d84f5d8b4e2a6a5e6c04103791a5627c8694976b2e2c5ce846b170529361388f5c9453077c8ab4957851602ea4a2d053176a147c5e640c9928a255c06180c912ed25164a28a4d018e289a4a3c1510b4e27ca199ca6d14520ccc4a3514b9722104c5b251498c2630d2114c2291ba529f66e98a7d1b1d44ee67391399c0a0ac475f513798c240e2891ce13223f0e1c756511d970a11ac5c6511b85ba3902549c0c31525444e0638fdc956310bc5638b07166e2d5c20d8ab0877f1ba41df510f84861b42884c21b043d44065a2899716e9037604180dd1ad22cfa87ecc5701ee349a877c67300b218c417082fb044d3fce0cd8ff2965b2cb43b24bf597ea087a868d0d10ead323634e8c8c83cb01340f2427d8bae09f2871c63122c111be30a846e84070e2410140d781ae466a86cc0331ec93e9e2688fa686ef04741bb4c11806a30426c5c04d1b15331e0ef8cc69863124c6184761812e1d8244bc03b112d01ee0f5807aa18f0b4c863474d85561d32427c50f109d30b630b8c2c8f1b14543c649a787a20f544d350d589d60bb46ec50d18fb23f72866cb35156943067ee8f8f0b7542c61e781849fbb131c7ee50af8d021b4a5edc4d117b542b61ae821e9ffb119c7fe50a98dce0f8c8764f9d9f3a0f3c3ac4545810615144154fdd8a123f72850c18f238128d627f80828313168c2848188936328d41e789b0a13f0d7c8855093889a3ada835c6cb123d32be2a0906a94fb0ac4657495386be087a420c841065e0cd453e484192a60ca44b040778ca22ab403b46658cca2102842c6650b862102573c70715cd420e31e8690a0f314d427e5075840e08141324fab890a14240c78faa92a30cdc19d895097eb0d7c5fa50699d8e3e4a74fce9f1c5a0e9475b50519cee3a041d18e289c4f0d2410f40e7a0a2039c0154bf58cbe1b5a494c06f0a2a04423dacf89021506b67138bf482e305c40d644a7a2ca1582071c52d0b6201bc062878d0d4a14b424280e30fae1f743da873f094e1afc08849279252249c01543df86960f7a6d2c2831b490f7e1ef9084a0bf2fe43808bfaa0bb0d8422f504b8c7a1a627fec5050105389e5d0870517f52ce659c8ba09bef07842f74aa78a2a2a9a662cdf71c4e38441598cc49c4f0abc1588cf29bef33f470f82ad1dc5349626d8c7c954b077406e8aa50b323ff268bcd171a4a0b7c7134d1785920b3468b4de195ce1c145764aa581ba074a146caa51bc20a541464de19bc2383a4fcc7f11c850dae8258d7906d516361e9915102a216344fc436ba0ba3f9c1b54df580662bce02c862f15e537c672e82db1a39337e6508c0d0306337a6cac0351b291e2638883448beb1cd43c445f38be617d43434de1954a0a3c6fa428d9cae0a34742482b88ce13f4041436ba0960dac10f87f18fe220ac6f0828f055237c26f0cdf7053a3782415c7f110560abc8a5505d86d6412c148c291043d39fe82e8e7f19be0aa46754e7f85660a9c73f505d9cee339c1558ebea0af461c538504b8faa07c47f681baa04b08246728282a037141c8ea4baf8bb22eba807c20919ca0a22738c61d196d35ae36986330dad35a62338ffd01053396346808321dd336e32b860e99a7336c6698d6a99b739c4669ccd307260e247394cd39ada0e146b44ccda096183a148cccd19a6336c1488ce499b7334c72d82a719b5334e15482ab0526334a804c2d31c453ff62a284fe9513171c54441d7a06e075a7fbd01b14ed3fb604a82869fd319541a14fe78c4e418a7c2c46b0a3a409249fc4c7127d36fe193810901fa325a6d0c4b121ed2cb63928c82956f3f44899816287e73e1483f417382e63fa46df83f31b4128ee68683809447288c55b8a3b083610845224a3b965a28ea14bc2971fce37a414f8cbe9fcf0ac414c8cd4852f33e470c82971cc13ebe0a38ab8894b16c43da87492012129208fc31100ba13e408f8fa09f4f186401c846c9f43025c0774f8b8d8e1b242614c2b89f2157a518c02f2359288608c8a6e942b01947c547ab852603f416688770f560d0224ccc2b093216842d38a14883b288420e8a309b7f3fa46df4aa983061b5220ec41d083e2aa22e7c5cf20ad0efe11983be96630f4c598436386c6087a731c2d31c5d08e602d862f05a6398a0bbc60f047205da7cccde7070e391a7cac2df05ce38e215ec2bd0f6e087a7c9c2bf0fe2087a7c3c5351fed) (ReplayFast.packedGroup 6 0x84c3b3875f0fee1e0c90282c705ae3b4c65584930c9a194431586f104760ebc7605205867e11341258ec0a37b362c1278edb1c72084c169875f0f060cfc22682631d811c6648f8275049a31cc0938f9300821a8c10f8e15242246f471c920523c6124c25c84b31dca3b6c38c8f06a40b09d41268c73123e3e4c04a86a31c2a48443678d8b1db6098c1098ec10ebe11343c1833f058e0a22126c275123e09340958127185d093613a8f93123e09348e6c21f01b201048afcc3b054a31c2126d21104ea0a2c1268e131876457c68982db240a38443098f831c0a092c6ef90bb239a1daa902c24f1bbe431c22682631c09457e1268e130cde0a2c9088f93237a377c31882d5221625361868e0b0e2e1a143c5c7ad0f150936145921104ea247c4a6824d0d9e4814610915f1a8638dc77190bb185a1dac6e984930ebe06cc810803d1505457e30d88110879308616a82db1a3110f61098885007630848af84b32082159421e81b31fa1485e31686311c69481648f828b049a48146388d431dc60b6c30b8f8304963afa90ac1a11ba53e0e31686f1089a3e0c388833ea40b02d4145861b1022084c442803b22be30840308c26a0ab117c4bd4c21984206cc617424d9b16093482a92051a863b64909d0bb15f6084a902cd8b2407186c4088213110a457e01e81b31b9941566218e311a32084c16d875f0f060cfc22682631c5909366c5824f18d6306410982db0ebe1e0c19f844d049a31924a6c28b24223e4c82a92031c6e0b54885830d1da21c5c3c287811e7229ec3f990b9129a457a901d1bd1f2541567c9891f04ea02d414592110cde186c8de910b058e0c347b0846920aa47be40888850002180485c4f618c363d8238cc719042541567188c43096641547ff51e380ba32ae6558088a37b0c248854f61a37a204410988851d96000438b8f61217120463378810a37b38c48f78e2ea35f20441094d7f8172087a13ac91f04ea02e49014aa1851646f2405c61b1afd09d613a91bc8bbb42f4249849f15410bee249847c84eb09d414591af2422202c17d8ee71dc23b9470a861b0bba042425080330eca1d9c3af834715e61c943fb8783088a113471c80730c9a0d047698ec100aa18ac16383af04750bee14582fb1c26384470784a119190bee908828b05f63b7c77184a10c2e436438c90bea3bb0c248f1480b84ea0a2c8d7806d1016088413451af9be63a247458c85152d2a868108e8290170a2c13a86cf123e2a844058ee51a8a385486c805701fa00cc3b28dd50e4a04ac0398493093e02d40d985651db6463c820480ba42246bc7098d431dc63cfc40590d8a35f48448d78e111a263cfc3c191cd902a209a8d7d2110bba1d7c3c18f3f23992a867c98aa11c7246b618490b2954348441458275123e2a8417d8ee30c2e43643b387f7217e124c24f90211db12a8613a86cf1f26377c18492111f2646b470582d915d50bee1458a9684eb3e4c48f809504ea2a848ee82fb1d0a3a2474586a10cde46ba17dc91f04ea2a848ee821f00b248443518e450ee21c9417d8edf1c260424019807323db124c24e8d511db10bee48f8f930cde0bec83951dd923e0a2c8f68e851be63a248ee8e8aa3db016490891ed1dce3b8470a8109006617743b287bf0e4a30440398edb092635428f6ce4505aa1dac138875f0f020d040848e0f0bba3b7a550c91f04ea3e4c5508df31d1247b48fdc28b1fd947c62658e82a3db3a2c74291dd8d422a5a550caa1237b480c48f51b5821203f469f4aa18516484448f827515423b9c7708e151c72186c0848033068e09348da4aa1923e09d47c9828b242218e46ef8a971c6d18e641582090c722a828d7c2fb05091a8e77382a51c2909d613a86a324050bee31882c705f643126e4c6311b9243127a2c66f219d1a8e02c8d8b1f260a2c3518df31d1600cc541875d04e242ec85c8d2705d646b474046a385163d1435c828b1e8a1a8c8d78d451c2a0b4c8fa803310162a0a8d7ce450ed609c43af87810bba3cfc6894f459dce384c722803315f62a0a351c28b0d46383470a86190cde180472246a385163e4c0198a830eba1d7c13887831c8a1a8c8d68ed28d471114168833e84eb480c14582751e8a38a471b8e390d4647ea7a2cd8b1f2609347a28df31c26385435191ec9e8b362c0198a830ece17fc7a28e831d123a2c30e869f10953d16908803315061d8c3a191af23ba34d48f883831a5e0e1c6858153084f06cc68341538306054a13acf451f26025408d91bd1be6384c70a8ddf0d460934184806704ea3814075844d084e2b1416c91ad1c1546f61458f451b163e4c0198a830ebe1e0c9028e291c6e38e435191bca40b0a2c08d8f93012a18e4126830900ce09d40758427240a3a24745869f152d484635c86ad1dcd48161988f9304122a827a2cf4524073fb47c951ff872a47f66c281b31ba547ee7148ddf1c6e38e468c85dd10163cfa8fac0fd068147c669e8d271a8a34ec8f7c21310161c5a8dec7171c5e46b6186910a9e8b0a2c34d8f451bbe38dc54b8e389e8b0a2c34d8d8b049a46b48f691af20d21a6c16382130ebe1e0c7a280570ece17fc3b287250c3a00cc8f7834100e239dc8de8183238147be34d80fd10973a244258e8a9e8b34d47a28d26a3db37cc7068e151c0a344c07e80351e7e015c3c2872300e2060c6ac81b31b1d)) (q (ReplayFast.packedGroup 6 0x393433782d50c6239143be90cf04e217fc33c87810cfa18641a0850f1d723d4c75d43c58c46484410283c511ea183c32e865b1ea23ee47ef8fd1084f06cc89a43c58c46081436986570cce183c04190890a8223c21c1ce4505aa3d8a1bbc0fd185d0d1e69d80fd18d10026004811484eb312463888771831048e07e81831a0d002602591cf2422090c11f86cf0012048c09382cb04ea087c2808347106e2cd425f4347a24e002c69f87ab1cad09d622686f1049a090c367823f24220a2c13a833f087a0d1c3c2822d027211840f6870d168e1b5432883c50926259a091d211012602ec145812318ca3af47608ebb1d7e393425081090c260b3c85e87110681048e3679211089a048c2f78461174625ec5c6852504ea3b72091c44d00ce024c36792110366048c3788275068e116c0ef831301d50d1e4bd8b8d174e14947ed8ba284eb484476f8ee11cae184c1678f82824731bc76e8d83030604244bd81ed1281002612186cf047e012c8e79211001202ec04981270596113437884a7024617b409c9015174d048e04984a7036607d4091400984861b3c11f804b239e484414580ab0012049c12682cb089a1bc413a833f03661e14230870d174e194480a84930bda1592165cc651a6a3afc3d58e4c84eb1134378833f02461e1409c870d1e8e1592126cdf1059e0b346a2412382462c0a093ce5918de3b8c3d58d4080131b3c9088067049a11840938313142a3714226827500122e9a13ac44d0de209d45624009a02a002437f42759cb20b3c772424d80ce049c1898f56824f1b3c908845b024e3af47608ebf1d6e393433782cb0e2e1e2c1eb4127889a2ea2091cba7202a1bfc3738b470b360f1481789ea822b2a84091827518ae247c10f81270da63a1405c8e891d161a7c3378df3123e045469390d51c5209341278e86849b3a24745861b10163a0c126880f217a0b462499020849b3a24745869f0c362054425411580821a7c08a87191d063b144118e8709263232093c91f04ea048c62b80411d123a2c34f866f1be6049c168824d1a4e0d1c3678e8706ee018471482ed1bb2458427384930abd0dde30d8c2719563a0c249915304250d1e6c5824f1d06484c71442d18c36132426d867b202e3a0a126c2750246315c02e891f024e01047448e8b0d3e37cc30d8c271d06084c3b385ff1095048e550891f1afe09d47c9891f049a0a2c8e6915f0246363c1528dd2849b0934369921104ea247c7c9821f05a2384c61d80b1008238543378e0f012a0d1c689810109d643544c589911bbe132c78e8061159238321a3ce0f068e377c5728631129a1cca1a3ce0f06121ccc16c8e0b06ee363a168c24d0da6484448f857f05a20e0c7738ee11a8a0d1c0918dd4868f040430d898b09963b6c7628ee5112238e41258ec1089a0d1c01d81b51b0d0e0e126857f043e247c05882d1123e48441c184271dbe38dc6a18631020235c2213cc210cde186c40b86391d8a485c4088885000200ec21383410f0a1e0453d87f321721a1c2758d188c7319bc31c8e3121aa34f240bc61b1022084c4428ed50076205a1c1c2d1123e0104369882b24223e4c04a820900c200ac1c18edf1a860b6c21e830704963c3c768845b0fd10e0e9018ec507060b6c6a08acd110a00ec0da8d06959b1d9c416c5ff104d0e0e1c1861b087a0c1c40888850002000c01d882d1f06109c1a0824b0f02437469a44278202109c685482d9d9e35046c18445020206cc82a443d95aa2574287852115b63c7456643838c363b7469f82db1f06092c75d42d1923e010436992111f26025408a83831dce3b8421e8e390e323b6c7628ee51046124c8b082d11da60ddc6ea4823822a01046b04719899620b44c584930a563ffc8998bd8887b3b848ee8df704963b043b087188707247c0208f93105604543699211012a0e0c21e8ec515ca208c7718e3722c2124c6b0cfff23224102572c2d505b238bc1bb8d9a9047186c3378ec5242e017408a80950412204444280010076205c399830d15ca03b4273868710461fcc53d878121721c5c7174ae581d205e441b8d611b06124c8b04733a33a1ccc56a4817836a360221ec43d1db2084c3af87830e2e3b44401c3771ba510f621e86391c623b5416a8f61061a4674399cdf7102d0e0e48f81150da620ac9088f93012a093c8ee8df715ca0b641c187330c3a084c31c87671dbe3b8c3fb849b217d0e0e125891f1f26025408a91dd04120104127805d005646bc3168803070606d47af480380823eec0bc8eb7011235f42498395100546be76783771ba12b961848aea8e673b5412587611d721c66226897b171a14945d146398c3619bc8d7457f849a484413a8c6d18e231cc2bf8c1905b6040427583410f0a1e0479c8733110a000400180cc8aff09d448f857f022e30ba2bfc275242209346368c7118e61c64621821f0da620ac48f8f930c7231bc4058c6b012a47741848067041202d4015826f0afe31a40ba844505b2077c562457f8612019c1048383075e3d7c11d914f0afd205e4ae852515c9202e24d882c8e33186c33782d523dd1a8e3788ec0849b2a8448f8d7f049910f64058817103609c479c8213110a38c400082d785aa42e2126d21104ea247c1268ee71c2a1a8c639861b0082049c38c8d45237a1b3c77282d71c723c243b5875f08790b5e0308c271db6) (q (ReplayFast.packedGroup 6 0x1143678291242208141e281392266128c0de81bb0c4e3dcc0f0860f0b4e0c8c21886e9200e166487644a3803e020c415853b19550c8e251824d06462b122d3c09700ba3ffc79080ec878b095c12086cf0522484410282ab08b611843b0840d03da077c7fe8627094e459440583c5060e2ff48ae8a12860f26843c58bdf17d629cc1dd8b768557095c1208205037a06ec31381991fbe1b6c8b3880a834f0b040048291022a069c15583e904da116c23087990c4e0c1c10281df0a7e3ff43078233086d0aae0d38009055607c40dd4545805e01ca155c1a705821b3c00482912422045409c81bd0c4e06d458f89a106621b7c04b91dd0aee407415584e71021069e1608009242204540d385450d9e0a4410281bd009e1b6c0dd8f73036a42340f581dd1126459c3f48343051242a4163822f08623b3c6768c691da238bc765857f89a2231a2a2c1a705821b3c004857f0375069e0d382c1022a08142a285c30db21b6c8168ff9206a1f6c88c860e8a8b069c16086cf00120a449088115040a3d4415586d90db606f40dd81470b4e44cc88891670a8a0d0c630823f15c1169e273921110220e848b2823f1e2a09320d3c1150c4e069c16086cf001204541028fdf0b7a3c8404181bd0c1e06d481a41a785821b3c00481150556139c7a886cf034e3f7a155cf51106e157c76e8ed519e23b7c005849f0555069e3679211037607842a2823f034e26822a2c29104da169c198853f812e47721d0cb8d173e2e147c28ba28583045412d82c1022a09643cc83a10cba19ac33481150582188c10287110a7e020c30743a1822a096416087990741128e6108e3905a635121d0c009058203d408a824304b23d441d0844d0c46484410284a30cce196c47a860e8947002416080f5022a090c12c8f510742113432392110a8a2e345c287110a0e06f40a38fdf21f638245cb84a3173d0e861d08c648a8b0b042a284ef822a13a631184e88743339c73f8ec1225e38b40178e450e5a029a0d3c3a1181e31c463981a718d6310c337861921c6208479e42c180120a4490881150486096416086670cd63d44277845b08c204e42b2881109ce20dc3ef8cf11dbe3b5419884d1131520467a885651022262c4c2899b0a3a33c476f84d11da920461d08637981e041c00544efa42213bc2d383a10212040c273855f19e1169e4c5897b089a44ba277cc0f18e23194635844d09a22e321d0c10319ee33d47a28cc88663169c60780f918310b0608a82590486188c00482912422081419882c110561c4421c845b08c206f47b983a70c1e0a2c4d08637074213f43ef42c1822a00241988259052213bc09c845b112a129a148c2c105211c4631186df18fa3f7a277c11500120cc43118205037a013c36f8fdf0aee056c2778f2101064182277d1a30abe41244ec850500ca4202155c10305550cc612c8623040a1b4c33486570cce0cc409c845b0aba06f41d3860f058222542338504834f069c60743a189de0cfc3c28a7b0742169e07e8103192913be2778c21020631ca198c6d3040a06f40dd804f074e183c16086df01063ff485991470a8203a40fd431d8b4e17640378320849b11148494009801219ec08a40098e22002408a86cf2422081412082570c4e0c7409c846108b6077c0d981ed049a202c41588b9168224ac80d886a849b189c120804b239e0934049805d01da2ef47ff8487131212cc10e86de849b093418f815982b22ba218ec62704ae090402591cf040a109c4058083066220ac7fe831d01d2478c540843090170d0c63086ff0b221912213c6270dbe3f7c63e8fd12116109a388c00904b60452004c115001219ee0588fe68aff07cc7ef43c59d823afc7168d351d7619bc86a412394f60b5a004c0090246045219ec06501d9048e02591cf067a093418f921102461b3c093895d1fce0a2c1e291b501fa129c6a28d432266323403789c08247012c8e7833d049a0c7c9088259059611342bf895d158a11840f681b31382048c6248c71052619ea2bfc623067a3ff4274c20519b50cf602591cf012602ec145857f067a0f166248c7118e631bc62182e10ce218b4416877c867b012c2bf86cf078a02f48e792110e2204e41f3839907d20f6c5a389a102120cf40d981b50aee1ccc80e8b68867b28f40dc8453063a0ccc5398bdf17fa28645bb84e915d10cce3c5833d06651e2e03c8a748e6704246e747118096024c05d821b0afe1b3c1e2828b24221c4438c83e30db6444481687e908623b3c7698ed10b363b2a38cd133040a3ee41f78fd118fa06cc8db913508ca12ac803860e8e2308147ef86db0dfa1bdc816901d208a20ac3078645091a20dc76e8edf1dc23b542cdc49f191915fe12c83c4887b073c0fd43c584da484402591cf012602ec145843d078a11840d981f5040a166c33e86d51f7215fc10e8507106e412427e46d58cb619ac1a18565105519f6102846520c23d422bfc21d0aca38cc76f8ee11cae3b5433882d50afd19ee6248c7318860b2419f87850f0229ec31ccf4d1031166e025809301760f1423081ed03be473c145843d0c46484410286690cae199c3078871005235d41c082c7123a0cfc3c28a7b0b360e840378864874331cc6328c430742317a2cdc9091186234444083f9116115fe30c8f32878b012c8e780bb05160f1421ed211089a31947608ebf1c5a) (ReplayFast.packedGroup 6 0x20440bf839d20e2103413a83b905a632546a18d410e9a34f21dcce371c6233243a68e3484eb07dc13a8e371c6233242688ad2839b07347aa81e1011210cc198896112fa111450941cd8aba07ec81a817b039a095c1268ab0834b06943ef8f930f5608241878ce507721b741cc47df840a45c23d5c1a50d1a020c1638f9304123fb41f88095061e0c2c672828b016a2084308861f0c4a1b7436b869b04ce09a40438f55226602241f7801b00aa12541ce8381007a1eac3c2833f088a382c7178ea51afa3b2c0fe8c3d111604f42318fe48f573ce453d8a830446377a043c55d0926021c0fd8d8f1ba245846cd41a5908204e4834804b034a3d0a1ddc1b1235509d644c8abf15ae2b7451683bb12bd06968348627108222a436b8439009640ac102869b051602ac7dc81a5158a020c2ae8699092616dc315863f0c7618f40d5859d1eee05f43ef82cd11fe0cfc22d87850f02095c53d8f4d197a09d471b87ab1c452b1636b90690c4e081434d868916ba14f4307847d003e22b404482cd0e32441c093823f093e0b2c539c6f1121122a610286c504b243d44548460908341a44208f551473069c7dc4841a0d2189c81582050d3628e430790f51ad618fc344863b0c7a15745398840954337845634841833e21041668ac694e7124c51c804b040a0a2c0558fb90b6e108c0d5833d059a1f7c6f080c89473422445688f1065e216a512cf190d2e36ac29a8c7d1f0d2866058821e9427398c69d4989888a40cc52949859d52383c1c78d809097081442586fe903325347c9830b061e0c443f4881892cf3b747198ed50c2a30d24a6c6b90d7e3b8a46ec1fb0451230e2e1903504ae1faa458cecb1da213446764885910a3b5a44ac3111eed221669e88911c6121de67780f91a79212e3138c60905b28ac0e94823857241ca410ca2b03b120667058d3b1d9e3b44717861b0471205e34c855d0b7e1faa408c1f503750b361668d1d05923462404c331061e095c22d47df9a8234746a18d190ce2184c8a644538e6608fc18d845303fd1cce875845a859b0b34804471998320b3462444ef8212040c67844a39eee40040f0909486ef1ccc61743719a2634bc1c78d068557025451241ff86ee342a0d3cfd1036646da08acce51279002615580091e32128c08a40098556069c004811506e207fa1d2cff10c950dc637684c91d123a2c337869f040a1b6449b860f0c56196c74386130c963fc47bf41ff8556069c00481151d123a2c7ef854b099219bc34f839f04b208fc04283db1d0e38a490b837d168e184c7bf81ff1ce6206c1b8836f11ba20221cfc9a10872081473b846103da077c27786f10f163a1c4958a1304b6418462b806f17850aae15581a700123a24745866f0d3e04541cf87911f9e16fc7ed91050fd23a041d2843107c640122eec25718ad0e96335825b0486157c62b8e2909ce372416382eb08663a021cfc6ed1d123a2c337869f0db640b47418619073e1774743862d0c96203c40a86791efe0a2c2688fe719c10e7e36d902d1d061b64745869f040a24dc3078c610cc20e7c12b823f0dfa40d4322848d07490e7e73b86d90cc2202c119822f06fa2d1c2178e73073e3a022eec3e90cd61e647a885651d063a14265852917b10e962ad8e85176e132c5ec42ab834e002408a82ab1d0e3a2c74483a50272189c2ee82571f72315c38c90cd037a0a2c0da8c8d0ea3127c74145dd827244cc7438e891d161a7c73b86f1174e28641e78b26874b3a24745869f1fbe17740dd81bd08e6114c7b9823f07b63a047398e29074a2d1a2eece891d161a7c7ef86130b4e39042398257047e315c7148cb10bb911ce73b879908c2116c378899f03da077c2068bdf17fa2ddc2928a1914e6175c3a88fbc85570aac89981a700123a24745869f022a096409c8e770fbe33842398bdf13fa0f545c647df801204541218e2904b6315c7448e8b0cde1a7c025867d1d0618642d38e4105c243143b588150cf21d861458f428b4f0ae47f642ab834e002474582ab022913a60be83bc8557096412d824318ae38a4744869f055633845f0847389a2133c74191631d090aae73b82ab1d0a3f7c3cc8461036607b45548d6c8557012c744866f0d3e3f7c3cc8561239e139c72082e11b91069e2c786d3034e0aaa04fc08d013d0aae1558139022a002474586d30d9e0aac3118e890cde1a7c10282590cae19a412d824308c21e6462b8e2903be15742738dc9058e0bb46938d750c1d0aae08a86d30556150404184e90d9d0aae3678623040a195c56c860e814f41e42c88c228013045400482ab0b4e11ca051c0a30006029a2d3c5a7040a095c12c83990646419c0de92090dba183c2bb85792069152e059854b24111cb6076833d1edd169e2d382050646419c0de804f0db21b6c90481bb0dfa1bdc307908d1f591c460f989da8b4f3f7c78c84a386464822239c009022a0814251832320ce11cc31392090c1e1b9427944738646482431386df08e6138a277cbfd022629ca251c009022a0c8c2518f192411128e004811505560c8c833820509463f7c0de86270c1e1b9427186ff0b8643da251c009022a0c8c83382050c46128c32d860e89470aac7ef432381723f9a160ca3911e90aae3698009034f14dc04184ef0d9d002608a80090582069c367825706461e6415583c583e606ea191c2570482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248348627068e3a1c36b8ad90c1e18ac31f868906ee03d47a091d70cf63d44670829103763a0c8078131011625fc62b43779c523a1c36b906906ee48348e28fe686ef3a2430990690c4e1a6c2ae84930c9a203c40a8359051640947208291193a067c69343599d123c4c33f8e410b4e33840de84d1036a3a0a1a3c6c521ea3a14232890f211247c448942cb8c1e00941444275840a08247c9424d84120d0a0e6c4ef0c6d049e00481cd0db609340ae83e908b6049c14881bd061e09964498288824f049c1328205039a09340ae83e908c2077c165894d08b60ccc21c86db0dda189c0258fe7017245f41458275058e247418a833f168e1e1c3fa870906b2183c630884b0d1e40541a34359968222e4435831b86b2222213ac6970d26182431f863b0c7a09d2165c6330cc21be437a8693123a3fea126c265039a049c18d82cb129a09341bb80f50cf60a440dd81bd07e20c3c0ee83a70fd20a2c69d8e2f11223b3a1bbc12704ca0734165894d06361b6c313820506ee44cc2df8fdb22221c641488fe7017245f41dc860f18c2212c31e868f0b3a095c3ed855e87732d0446f88f5117221ac4db888886ef049c13281cd06360b2c4a6824d058e1b6c3138205126e183c630863d0d1e0ddc14881bb037a0fc4187804f1fe642340ec81fa86ef24dc102804b1fce02e4055917d0ac20d1c1f186fd17aa2d1c0d58837131210c476643478dda212c269826d0b86022441b805512cd0b2e36d8627040a18cc12c825b0cc219ac34880171e86246489591331fb6459c0de85a71f9e30ac16586b91a8631c475f80fd089a2152165c2cb089a23d218dc265039a1b6c09386930c1218cc31f863b0c7a253418b8fe701623f9c05c85a700961a5c36d83071fb6444413a90a308661fa412b82cd068e257218bc291037606f41448ff311250c1e102804b1fce02e4055917d04ea095c37e9045035616746d684fe84eb212c269826d0b8640547ff84fe839b09940938371129a109c19989a1039a09d414883f1101109d6093826506e225342138333039a24745a381391342189c10285a7062e0ddc18d8453081a10a412b846104ea183c3478fe701720c1c5918a6d16e20fe45fe437784ca049c1b88427129a04e419989a1039a169c18b82c70872189c10280930632116c5dd845f07323f9c14580b9067e2a7c3c28a7b04ea183c315868f0c7618f4076833d00aa108c11388371c650c5e18b824108a50cce4b481f115860e9a0e6c12704ca0dc44a6842702720564349863f0c561a5c4d081cd05220b340498139134202f485181f707b6095c5a3837703be0ccc60141f784da116c23081cf2339073621c86270b4e0a0c1f881bd163e0cc41458919036a095c36f887708b615a421b83b9073a07dc16981cc884f049c1328371129a3f7c2518719052219ec13282050c4e049c1b8894d126e183c31e84a3049a3f7c38c829122661d3418d878b0646109a3c5cfb907de16d41d8442784ca049c1b8894d094609347ef87190522109c136424d8c4e081431f823f062a183c12688f48e9b0c5c19180931fbe44cc31384270dbe09b47e88c7d0b6a069c1f781e109f20cf48e886908e33169c1f8830f061606ec0de81e1074e1fa41458e2f1d9e33b48658d3a8947049c7ef826506e225343138a250d2e3c842518291034e1b7a251ca250d2e3c847a886930c7a43ec2d3828307e20a240dd821909fe00640f08cab08661fa419888b113150dc631382050c66096412d90f50d261a447858465097a3f7c086846108b209d6499878b125509967c99069061e09d448082750dda247c7c98fed016a02e4834830b061e02541f88209034a049c132894d103224dc41042658c66198433586fb0d22007c2338265195613fa13ac91f1f263fb405a828b20d20c2c187809507e2082409382750c0a187c31286dd1042253413383990fd2382c7178ecf1da234ec765803f094509d648f8f931fda02d405c828b20d20b1c185830f07e208240d2812704ea10e409c891d08b62eec22f837d073202141f381b306e21c644a6826913420cfc080878514f61d34307862b0d1e32f42b08e328e9b007c232821d01111c6631990f517e23c2c2db8ffa84eb247c05c90691f260c2c7ef82750dbd128e30d8c3d15f63c2213acfd118fa16d40d991351b16463413441278d36049c07a8f41034a081431387df0cf60a440dd81bd05060fc414481eb036a0a2c6b488930c1e43d42b4862b0c7e22141dc8d71039b32546a1874d1a8106967c982ab123d049e093920d238a05fe7f68fe71f25049e0bf86d90db6069410287df024e0a440de8289004a44dc449412782fe1b640d286670dae1b6c81687df040a1a6c7f3902b009607343c8815d23323acc0ef84371eee2a044e4855d0b3e1a241a1801f115a02248838719024e127c440890510ae23f413e88d0839b05fc36c81a51fce0a2c81586670dae1b6c81687df0d36073431f86890c76230c40b855d20720f8c12b9111094610d451181271c5e34ec1a38890839b199c36b82050d360d0c34c88ad16ba14f41669107048208fc09382cb0e32127c22688e8834b3e4c48f8095201d05fe34d81a5123e0a440dd81bd040a189c3ef828307e20a2410c8f73036a0a2c00c8021004a1b7c3078fcd21ea15a42bb862b1ad618fc344863b0c7a16740e68439163e) (ReplayFast.packedGroup 6 0x4c0248343070206e45508fc5162a0ccc16e8de718c6391a065c21f022a049c81190290d360ee402d855115421b6436d8c61068633348be90390c5605fc46e822703821dc439a80cb0122396c2658e548197032c28780ce8aa304541dc805b23c20c5c16f82e90c5e185c72d8333085e10cc1ce85c11f821dcc3fb864d167a124c7f18c48832b167409f819502c5153658a842f142a06e43738f730b3a1bf41de453d9a7638bc16f8e52862f379c6ef82df1a2509ce00482730a220d9c18b4511837a0d7c1d3431784aa1b3415d812d047a0d4c18b427380120d9c13942efa1e6024c8c980bb009228f2093c1271dbd09ce004835f06d20d4c10f82830a2240a48118b590d9a0c5c122847304e60d0c119842f06fa0ccc2218ab084e70d7c10f824508e6091c1b4851106a62a8417783b90126067c05d853d009201340dc8b150666110c5ab82731cb2312472a849f170d0bbe550847305de0ccc21783b51f8a380c1738f9885df0bbc1718e5c862f408c814828309ea2a841a183170dca1914246819e89eb06941728093162a30fc05d44ef98e231cc4138c6e899f384c70a8e111876166c70643178db23ff40d288ab062d128e28081a5094513364158597155613f401144a3913e228c4528fc3114111ce7028aa31d7d0cce7298e0b05323b4218bc333068507de0fb8edf062e33d2229cd43192a0ac46894427856233b208ac1151c6d0fe670882991cb10fc67738ee31c26396c6388e370c2e32ca1dccd43073f344c14c8d1c86f7185c87490d885cb0dec1728e3905ba39721bdce531da60b8471742e585d60b9471143778cde19e4413861b1c210d1e44b864c866731843228489091a157218bc4cd1db10c2e161858684eb3b7c70782b119e107de8e184cf099633ba0d2c1a51c72388c1738d18834b06947ca82e11a89069672e82ed1a3905fe568895b0a322b4a09cce0d05323952093ce570532383a08acddf0532388a004c009024e021c08a81391e32482405c817e827307dc74381a5027207cc56183a7037104e60fb8e871d12184c35881390926226c8068f2103c21a4434b87e90c7e3a04714830f0632109c7204139868e07dc74381a51d121ac4899813904ea16fc7ed911109ea1fa41dc8e8110960ec4218427583ee3a1c1bb81a59d121ac47c98df3034a41a4188830b06660b1c6938e29092630b20fbc2750c66187c87a869108ca2b8c7908e831e161b6c87f4115810e049c0048275022a1b5c2a68275022a1b5c2a080831d0e3c9c7aa869b1d120ccc31387df0c1e18fc1bb86ed0db607dc18b43779ea23a0c7448139147233842688dbc86670ccc83441159e4e1b1430f90f51bee04521a3c55f106e3a12199c2c722663a243098f93123e37cc1858311034e41047148d271d0618bc02d8c2d007e089c24f876b18ae1d7c7f1828b18790c1e2e3859c83ef184c41190631c820a2c789881b0e1a194432584930c5e40fc7148e830482127c62b408783ee0c1c0048127010e0d1c7438e890c261ac416383330dda09d449b86d90c1e18ac31f864b1c52203461a827100b2016c1128c571a4e095c18c9050868f07dc0048127010e0ccc13a86330c4644ac30741f7810e0c1c0fb8008860f0d1c0048127010e0ccc34b86db0d261824319863f0c7618f418b867b060d09ee268827a86b318bc32543478012049c043834704ea0d6414886d90db6403c18b80250c7e0d0a1acce891d0e184c34d83330dda012c36d8f43051602e41ac902d10363a0c38686510c96127c3178c57048238a21b8c05b18690d1e333808686671bb474482751f2637cc30d9069058e0c2c1888e291a4e016c19983471d0e18cc36c912b06850d1e3588c34866741a40fbc2750d161a340418342810f049c00480871fbe0d1c0fb837705220ccc1638e8906e20dec7438e290d62184c1cf825718ae3f9c41a828b01721dac40a8358873f0e7c2394377858e3a242d3830b061e33840de8e2908b609641cc82570af23a1c62b857f1d0507de1a38fdf1d121a5c19986930c6618fc31d863d1d0e1ac40ac89a107e239041488f2901260ddc50a81f70b3a0e641ed85771b510fc641183f105063384693891901ee177423943779d02116c16e823f1c510d1e48f8fdf1f2641a4187845f036635b46f9845b123a02141be838f1ce50b2e2ad80b30ac50aae87e8ce0810f049c744800905960b1c04383471d0e1b5c155837b1c520ddc597879923ae154418782571ea235e462b8e83195a087a1bbc087068e0aac1bd8e291d123a1c30986d7058e1a6c1fc8e4105220ddc05c84db043e3a0c6568c5704ae39dc378845b10f20c6469343778d1a1a6c2ae849306ee109e64e8d2687f3021c34680830d1609d418787f91d650dee120823f0e650dde48e8a290d1a1a2c18c809301da0cf475986eb23150aae743891d058e1a6c7c9891f1be60c3c18583110556116c22f8e2904d2349c04283e7036601046168d6d09260e3c044837b1ce50d1e34680830d1609d45a140878d1a020c34582c70d3609d4307861f0c4e1b5c7c9891f034a0c3c1858311012a3fb4134828b016a02e441080868597049c004834706d641a431388a905961a64315863f06ed0b2e1b590690c4e22a436b8e8704ea1a2429e8b5d0a6e183c1658f51115a3ca47418241047e315c73b849f14e50d1e0938e8904ea)) (q (ReplayFast.packedGroup 6 0x5fc9038119010e0b9c096800901620d6c17784a68233021c173812d001204640bf42e782fe02c4043800905ce13fc1b28087001205fc05882e706b6091c87982df843e00247f682df13410b9e1a582ff05e60bf41aa821f0a62049c1dc82e713361b8c78e852885cf03fc12380ca816305fc1038009010e3f7c058812d202a092412282470dfe411432084651f65046617f82fd094d02c60048fdf0dda05fc043854d0492091412382f10a7a408417380f5023202c410f8fed07720fe41748d9501950b9e0049207010e00241b682b7049214f457582451fbe2a1412382f105ce13f41f842e78a0620dc72b8ee105ce34fa2a6c0091fbe05fc103808705fe20ac36c822f0c1d0dc65db8bfe82ff021c1b8835b02fd13fe298853d06ef18cc349417f86ee05fc1b88009010e087c2a68125008245fc05d83e904c20454049855109fe405425386ff0dca1a4a27fc2e9060e0fa454281150dda14f427f8c350d2e06922cbd17315311536043854d0252087c7f68a988a9b40a4811817f06e20fa4330826a89eb35946ac82991b09128e7268ebf0532381216fc127019603fc1dc8a990126077c075417f86e20024043881f02fe0e1c096834f0aca124c1ad821f204640a4177811520c20ee417483070d6218bc72d82df1e621dcc3fb90d30c9d0e1e298853d0c660d3c349417f810e207c1b88009070e04b41a7815906b6087c1778115077205fc16f84551b490e1e043881f070e04a40588a9c870f021c40f837100120ddc0ac835b05de13d434b86930c7a13fa1bbc087069e0dc60048087070e0dc4096836d015602d415b80090aca3f7c54090150cd6021c36d86d9085e1204822825d0dfe1b9434982e506ee22ac0864371810e0024251853d1fbe1bb42a68119024a02c410f8fed06e2049a2a6c08700120e1c1b682b7016a02ac251853d1fbe1b6c49b917d06ee1a5c349848d0c1618ec27f857f0dfa170c2a6457f83563d9a2a6c4d31ffe09aa1bbc08700120db41458fdf15d60ddc0d282e504ba2a142a644a3810e00241c3857f0cb619ac6a88597023202c47f686db167e1a4c25183428b2f15fc1c3865b00121a4c29889350da9164e2968982870f002404382c7103e0e1c096856509260d2410f81150aa2164c17483070c5e089c3b987f71f92193a2c9c66b1fbd161e1058b4711e6236c20788b68aff00247ef4387810e002440f82c706a20d248119029043e04542a8857f0a7a0ba47ef8307070d15fe0048d088aa3016402d80cb209e0ee229ec53d1dbe1ac476e453d8d6e1af477145318a623b8434f8ede8a631aac35b8ee688e700247ef86fb08e5057e0338fa08013057c00485310a921382298c00902be4822277c2e302fd057e043836702bd13367098de70ce219da23ac2e505c7115454c415f8012021c0af86c922060b8c103863f05fe1332178ca8505e10fde0d98a9885c7002405c80b71e860024171808702be1b2426e84752392440c8b986c70172087c059811507ee1b7c540842f066613bc12e879d08e6409c1d18443117d13be2e186ed024e1a6c178837116e601a453743f78d8e0ba4364812709261a6c1638305227e0c0c67283b90666082c6168dfb1bce0fdc42888d30a32235a171c009010e057c364910306a60b8c103863f099b164c34c42e380120c8c043815f22e61b2400480b9043e049c1a986c7015a02cc05b869b09ba40f487b86db03723f1455082e304ba11cc18b8fff1e56467218bc11507720c5c16f8cca85c70454174862f060e13bc171805909422c543268333101a0b741388de71aca3f041c7839d06fa391a0afc0090172087c05684c90d36021c0af86cd09b60d4c266823d048a091c2778fed0a230ba41fc8307093e26043df88130c9a194431686a2899b0024191808706a600240af86cd0a6e02cc266906504ba02e410f8fed0a220ee402d81148a2302e410f869b1fda11cc1748115034a1bc41838c34899b021c1a9800902be1b3426d80b9043e02b4264869b09de3fb4216c2e9022a0fe4183862f093e3c320afc08706a6097c32b865f0492199c00480b904c213347f68aa105ca1b7c216815e899b002404386cb220602e410f80b31fda183c55082e511ba082c0d2842f03a213341de44ef850a032a267ce1505323972265c6f110f10fc60338a2086ef133c1bb8ed91db62a5c6354377842618743b385ff09de0ddc771849f07e10dde1bb8f131cb90fe609c8ed884e71154612402d805a3b5c2508c6a82ff05fc29e402d893612746374009801200b41394371822a0ba418383b905c60dc21c3c6ed18690c1e30986171c250ba61fc8ee285c704541dc91e1062e0b7c30b8c4901fe12846fa402d805a1444126c2bb1fcd05fe0bf8d1905ba34720bfc2e905c6388a016c3670059032e61d8c7105323122016c02d06160d7c557403d804a004410486d90db609346308893211a18f4183402d8d8e1b2434d917306be0da41a9821f205243cc81180cb048e18fc12286990476183c1a184730c22189436e8fc5005a024c05d801300920e040678dfb07123562016c4e7024e0ee427f85990b2e00f405d8013005a01241c0817e807b00841c090ed0b82224c01e817f819e384c7088e0d1876132c24d80ff0a61033e1c383951ae5032e1af8369204640a410f835322e61b1c36481150196024c0cf80bb0d12) (ReplayFast.packedGroup 6 0x5d40eb43f18a5a01bc002836d18b50f0e4b589b713310c862ec8320877304040838c0687430414647438783c23f2c2f8435d8a4625d2016c02d06b90dee05581b3162d0dde01a846e86eb44745cf4365974e1354529414382860dfa169c2d315d50d7676e8c6d093e3b521aacbad12890cc62338a348647482c4ce40198032421a18bc97d13461c144ce4307802211fa0e3c1c709e602220e6c1cd18ae33840828e8485e3077c0df42e385c62672177c015004e058a173c13701d90b9652c8a1c85c7268438089a285bf02b43bb81b885a72b9c56342cd822e019c0e791928597073c29f411f8dae047c36742ab86620aaa139cd4305263472132c2d51ef63912126c06f185d07fe0ff8db2846b395c7df8cf0846309cc7d24207858e45220fbc2dd162a3b420d2c6c91dbd05fe309805b0de20bb461a41599da22c546e9405f80be20f2059c2d31ec63c22058c2cd1e51021e378837a80cb01642a2403d8b72170c7a740238aba1b32004c023010e0024118802306160024059823500460c2c00480b3010e0d2c17c817e801302cc05880230012021c01e815904aa14f4032825504a606f40fb869706ba24640d241598046021c1a481f6807b02cc011830b040e00f40ac420780460c2c10480b10012021c17c82f700ca3ff468440b380123f7c011808706b607dc0048fdf010e0d6c1a780b2816302c40438009004608f4185824d05e6081c36c8159126e18fc307424d85e63f7c1ad8282846b06f436d815d04c906466248c71053e303a058c1910162008c043823186b607de1d381bc832300247ef80b1040a008c04381bb037a095436d86d9126e0e9c7b9825304a2051c027884b211a31841a4835d077a170c2e3842f168e48247a883a11d3e06940fb83c30792272a058c023010e0c2c05882f9007a06420d2c1b5208900f60dd81bd007a0a220c8c02300123f7c84c808700460c2c55780b180460c2c058819102b308240dd81bd0db61b6485982891ffa05620c8c08701620d240438023061605fe17b8ffd041206ec0de86db0db20a1c0acc8930c1e31842e3819103363e32059c02305060c2a058c0091fbe008c6018bff037601e458f8a748047008c19180b08047021c011817f016645cc11a40b3810e002405880b90166008c0bf8231043e02b4264824d048e0bfc0d280cb09fe0ee4124824509b6015c17483f9006a127c4c087c10e4e01d41718158849b021c011817f046b09240324159894611740c1815884630db412482ff00c905fe05880b91fda008c05880b9043e02b40598009010e05fc12382ff01960db412284a3034a0ee42cb81ed0366077c27a81831382250406189ae834b404c403837482ff008c0438247016202e410f80cb02fe008c10380b30992021c0d28249048a144423284db0c4a0b7c11a860e834b02c405c821f019609340bfc023040e02c405c821f01661324004808706da0924122822f05fa14447fe8fb280cb04640324159836613d2032cee30d3e3b92011c17f016202e410f80b3016e00247f68ddd022a0bbc01183e902ba1b6c03282e904d618bc0ac853d0d4a1ac426d8e131cb63b9c1fc86972146118c01f85330772022402d8f310122006c24a876b0e1e0e0427a813d1d59056605c821f1fda0454174862f060e0fa413584a30db6057437680b3016e1324325880f0ebe205426681590d261b942798fff207e02241fc8055092a00fc61a8317042905660ac8fff026e41920acc6d9167e0694453880a80cb02c405c821f1fda021c059800905de05fc01183e909461b6c0ae80ad016e19ac13086f50df240fc06584dd0596019459f82e70cc1019627b859d00ca28548ac91928047021c05880b900120bbc10f8fed022a05fc264802305d20c1c3178159070e1a9435884db1c26396c77383f91b56428c01f83b91e621dac3dd895508e1056605880b91fda087c011808701660024177817f015a02dc0ac82310d261824305863b0c7a13bc8d0857f09ba15d41cc903f096a09aa118c0b9043e0ba405980ad016e0694172845108aa09ac25181b920ca01743788137126624c43bb8ffe8047021c05880b3017200241778fed02fe087c05680b704c2097c30f80cb09460ddc1aa838706ca008c78591a3234a412431a857f0b2a0bc451e81b9232607b422a823105ca0ccc4dd871a86cb069454c81ed036611540ef84f50666060c505889913850d56043817f00120bbc0ac80b10172087c7f68474804714cc32e80830046183a178c9d90aee1b7a177c17f049b0d3c043417f816202e410f8087001202cc1b6881f022a37741638fdf099205fc26d83f908c6093417782e9060e18bc35286b1118e384c72d8ee7019600fc182825d0772128c02d8f3101221dac387875f027608541c0911e85df02c40048fdf0db21b6c04380b901660db440f821f016e19ac32d847304c20b2c08680cb05ce160417885c108620bba178c30101d20bbe1998643074622fa173c02702c613d40c1886e849b02c404380091fbe02e4059836d103e05fc26d86d9043e045416386ed099224dc49a866105d210b418380cb186a097402d880b060a0ee20bfc6d90db602e410f811501660db416386ed2206137481f8a810cd60ba429e8307186a016402d80cb0772097434183010b0e202a058c087049a02c208cc6a50d623b9a058c0090232))) (q (q (ReplayFast.packedGroup 6 0x39e0738393071a3a82073cd77070a35ea067cd57019e0e4c1c28d54811705dc294896480f3002c073914300f2300403c800b01ce46040ef81ed0116445c4d18a7704f61842045c1c900f2039c005918103be10e453b85ad076d01e60e480e7001646040ef916d081a450c13d808b222e01e453880e70016450c8c081df0392022c88b827b22da103403c9101164901e603c8a4914c6290c51b83f31295022e0e480e7001646040ef916d22860d8413d84592216081431382c914e22674592840d02ce0f9c3aa87490ea61e8c88586270dbe081400483d316623cd40a3838d037a022c0ad88ad1596183c0a785b723a1056e0d8910b040a103406183fb0b1a35d4696408b91b22af40ad858d01150b2603c88991296298c447907f0c1e1fec32b818f0d9e1a043448a65018e29a20e4c0e7001646040ef81ed2286072488b8a1d0bba277c4e789d71359072600580e7228646040f6887103be0d8413d84592216081431386df0c1e35ac37485070cae1b3c34086890c7a15742118165128617744fd89df135a0eec50140e7839207d407341c984f6002c85581c90696445c1f484610c9607b4321427b8172406427186250e55072685582e30012002c86b85930ae60b9407381df0b5e192c0b380c30b360d6c22d840d03921d543a482c909320e4c1c28a8d01170a2c88582050c4e086430786df0dd208cc1de84e9029e022c0de82910af242cc6988c911a66186413d4499a1ae030c17284990dba442c102860f0dd208cc1de814f037a0a440a38579216620042718d3719262f6c69c42c985c6435c32580c3215600241da8f73070234340de85a707260e446828cff1a020ae41648d028b4f0b8c86b864b018616322cdc00b086e0d6c22d45938b26077c0734593a15615cc17283d30b66435c1718009001616bc32581670186039c03c8b7514160f9c4cb81b10e8e160c3a98b4500da051c1c687a306b641d41fd458d87020ed40108d0d0512345c68d43fb837a053c1fd910b0c4e183c3748233077a28ec68b457383da039a24cc2e509323c140a8905f17e51546619883e8a8b1b643078fe902ea1b3c344855c89db0cc46b58342876f2bb44d183b716f50b163de8af505891166005843722d905de5d8817687d747944ea403d86c202e416284e3007a27221dbc1130b4d05de2a88bc30a422f620a7c0b52361052e1db8176801b053c0a5800c87d3002c1a5845887cf43840ad81c88737196c8bc436f88ce119425d417180fa05c210dc96d129610844b0420d880e2a320d1c5c30b2505d637285c31a55039e1ad80e682b72af44b780c3148d039e230800b8faa0fa40ef81bb1d6a02d400583eb147a077c36d86fd0dee1b6484a9167004e05d441681ab203e4002005c3e9147a051c0ef81bb016a3ad483d88070782002c1b0905d22ae10340da910b041a081412c825704363ee404283e70fda1b3c2bb905901ce119c8d384c102ca056c43488d9118a24b4852836f07361e5a0adc86510e2246c8ad890c81cf183c31e81aa80170fa451e81df20f60e641f3835b00fe2eec21482e30346056c0dd80b51d6a06d42bb910b040a096412b901d0aca166c515882d01ce20dc0058a1700de2f1a0d1c3e9100e077c1cc808506b601fc3058bbb034610a475a80090a8a1634144910b06de08fc6cc86350a890fa61f48637238a0f9c1cc83db010a1fb436e857314e226cc53b894b14862924446888f14c6183c83f86570ff60d343ca8a2f09da42922b9c7ed0ae630041ed80850fda44042b9c637010a0f6c8e283e70cee15cc4d186118c222dea2b9c637238a0f0403c905d037210340a38573188a1d244b8877f16c919de1f38a1d010a0f6c1f389e1132e27722eac5d70baa2f5a31bc3e907ce0e641ed80850c6e01fc321864b9fee29c2321c64305c630042a28611943a2f8c3088b488c8744043808b47132e2de231bc0b9037a15e42714635929236ba1f9c3f32149186e2a28b748c23416c83f460b998206e21c1c6ad07050b961728a168bff1224246855e8bc716f48a045dd936601e450e45b99c160e3c75245af9aea2cfa2d3c27d17c5166e304869310550d76297835c8a3314645cb4175885205d22cbc69d1d2d164e3728fac8b1b2d1c3808b488a8b15145bc450d8d120d0a098c1310975140e292850289af143426b41b7851606da2c3c6a722f516060238c268aff17642c644f5a31a20ea1e3c50909e90dc64e383c686ab0d541b8455181ea164a067c391019d153e01790528627184c85e415f8612057a166c3130599103e1fe840e8a9b1ab438b45458e022dea29ec0e9010640da298c5e314ad14462d08b808a07175c04d85f889ff14ac2928b7c86cb0d945a344d78672026c06284c7021e135c39b85cd1e3d02be20980ae89eb11ac2ec84f4880b10145d744f79f561f2a0a9c03102a50c862d1832089e716c427944f5890a20ca279c5d902a211ac53c8a9a89df162c79a44e580de46ea26acfd90a0513365458c1d0f1912d60b384170f61075e32181d6894f400c7f5406380c639f223ac7ef18f60dca180c30106d906de4a88335133d00763478b1a801f003c00f81b6801f06dc00c800f003a017441644738a9e13921b9c51b06e511c62d78f8088df2e641e98b00885b10b44f543c7878e27b2216cba707a62c0a1fcc12d06d9075e8618b3682eb) (ReplayFast.packedGroup 6 0x7e00f91cb010500960f081ba803f007c04180252136150479381e110561a3449e4025804a00f60148ad8804b007c00bc90f002e0094302800b06d602ec1438b1f007a0d5c0cc403d8106119c05c401f810600f400f89151232237c10f80df0012100445c40df91be1194041853910ba00a449985351e3244cc06e8df7120e21ac47a916b1111007e304860d0c0a04340418f210052005c00f90fb2266022406e80df123214d410f82c110b2242442f83f110d9037e01489170e0623aa06ec08321f6005c012800b03ea17bc29a816e807b00a404180170c1a00943048605099200f40868f210cda43ec89980df01ba002c0fa816f817606ea06fc0290e0624ea06ec017003e0224014846511ee23b4474886710aa1924235889c807b08dc041892b12463c84483846b0c0a1824014866d126616940418465002e007c87d913310ba0224435852100de31fc37891d30fca1f9c797871d09de1e4a014c03d126e182430680290c0a0432014c0290106150c7ed403d8106445401e802906d623ea01ec0290aae243421c8467010600a406f88ad01ba155c232803d10e2223c757912103d63f3420c843521fe375a01ec467010600a406f88ad1ad202f406e892f111e448420c89d5123603cc2d4851d240100a6432803d03f2243c14b816f002e00a4012801f0db6249c486891b11f6287c45e429781061194842403d807a21c20fcc03d10e244b42df910502de23ec89681f910ca119404184bd111e243414b83cf11790a5e0b38f350e8a03cc60f88e684cf126c63c41f98b7e00f40418017003e022429d866b06dd06be0a890b0817324f46ba85050d92002c10f80170c0a02e20b7c00b004a0a1c0d7816f03df002c10f8fe70fe105be36d803d005207e40b741af8db600f48b381bc82df0d3c1b385ae807b057401e8eaf035e05bc1ad8824835f00a4757803d06fe075c21888cd11ce20bc45e403d83b607b401e40eb8896002201ec03d01d6419c0d740eb807a020c23380250c12007c075893d0512141434986c9052106be0f78083035e099c2be85650d1a163a133ceaf007a0d2400b80250c0a087c7ac828703ae10c414b41af807a005c30283311056099c18883050333087c05ccf590f6d00f6302803d0172005c7ac8fed035e087c0cc835b1d5e05740eb84311b96364414a8da6835f020c2e3803d069606641ad84651f9a3abc0f681ae85830b0419c833710a906be04180b9043e440c2838537035e22bc45a8707117106be0eb8009080606ba1a5c1ef23b500f6899835f03320d6c1a58ffd017a20ac2838025002e02ec04c8029003e00f41b088b50012213421f844b16190d8600588ae86bf06641ad834b1056141c01280170176002c2328fcd01323abc3e481d7035e0d7c00441af91e221fc46088ed035e233a1afcffd017a20ac283844b06c20ff408788d90b0a21ea1adc0170052183429e85c086971f240cc808306960cc4346857d0ac90d2e0cc8025002e02ec133c00b010613e44f888bd06321a3475781d707da3abc014837f04ce15f416442679d9a08ee75883851d8506660cc8017004a181411d80b9050a087c7ac87f08477066448780b902ba0db20ccc0830b8e1194012801701760d2c33291331f9a002c757802906fe182400f823b115a0fb4333835f04ce09b415c8b5d016210bc2e081d706b610ec0cc8361065e34a4669803c86c321341fe885286b72154478887f118223ac2888e7a8697002c75785af085e3eea18dcac1149210645ab42ef8826104451742e582d241da0e4c3270392089a161c0b905850afe34f86a51ddd09f613e8e931d321a8474d427d84fa1acc3538e9c84fb165c74a42279df61abc35d8efe83931aa43608efc838f1ab435c8efe82ef10045ab415b84664612098c29d1a21039e0738c8b05663452073c2af055a3262045c08b055e0ab465a408b994a0acc6c9407982621302005c7d5001500f643988750055002e005808b2302077c03c808b0db6002c1b080e707be1e943c8815d007a442c10289c90cce167c36b85070a8a22b40ad892110d222d442d8887122624140a881670bb201bc26f415b8baa17943fe865302b605dc5eb856704fa23520bbd0ff0ba5056e423884d23aa2662073c0790116002c8b683610f2211648e280e7057e1f7c2c740e784120c3418784ed1ffa1512045c35b0116002c0ef846081170d6c03c808b01ce22ec1ef85af0dce0574005845b0db2183c0ba815b0466460c1cd415b87020ed400d801302b5039e1ad807901160f7c2d786db02ba1e44005845b01ce0bbc36c860f02ea477c32d917681cf002480c86d9038e334c06782050c1e05d42b280e702ee14a4361899a838f1b6410583b50702183c00d801302ea056e044865b04d9022e1ad80790f220574005815b039222ec04586db06361254172408b80f21e440ad81c911760a2c21c800908161ea43c387a714f6002c80c831b02ea022c2b280790dca18ac163800b051610e40de80b50cb608bc13681c700aa089c7158f6b1c750c6e36c84470c1d07260ad800b08c201e40ae8791039206cc8c486db0db2459c24a860f05cb05d47f782e38cb644c20e4c37d00121b6c06786d920320b8c0e48205073617141a142e38b86405407382c982ee14a44ce41c98db208141cd8343021a21ac495831b168d056e005843708b5)) (q (ReplayFast.packedGroup 6 0x282226fc1e11d92154468744a7849a154418e81e3089e07842f6859503a602f404181470a261f840c78fdd03c2426c4ca424d8aa2020c01281e10bda16540e980bd178a3d6c00785ef0a0e167c84d8fd1063a078c04c81471d92129c28c824d131a128c4c9424d89be27fc037824d021611247c44519978a07847648bca89bf144c3f0818f1fba281c26ac06f1861129e4cc8a0f177e2f5c8608be4863b1544005871309bd078e0f181e11fa22e820f1c97d178a2e1c012809903c215440f1909b13de2e6c18e8b90894711ac82643b99576031c5a643a18aae1a620e6c04b008a0732146c9ab137e269209ac4a3026a37941578e50826b0a5409a4227816a08644884005844e001428c828d182d0aa62a0868d07721352137c7d107de09ba113c22707410a967f78bcd01110a8615082a5094e30e2152c2a5055230ea150cc5d18820a8463844a7855e315a1f8c48d0cae401a1dcc2f7195d048602c81211c890a366df83b8836f17ec2a740a78672029a031c063094e0222031c05d00c503ce037816701ea06dc0798bef014f14b424980f5030214d40538c2307e2164400c8e7d050a12a47ff8045051903ce1b9873701e6063c2e8441b88362d5a28cc10101f63032113c0ff044d0e8664b81090741145e160831a86bb147c5c142e59f7a319c17242978a2e0d7414b45178a2e25e4293801e8a2f1494291897a86bb14bc28b813706ba2e3228bc5170a3225ea297c01f171604dc28b451b832e07ea28bc517172a146c4bc45178a5e145c4bb457186a6163a1b7c9c50bb505160a2802a82c305841b783e900d206aa209c41315fd15ae2d085ad1399159e019820e84fb184c75342279b7e325c07b8ce2839309f40e486b5044d155e32b91a88a8b185424f8af28a8701a40154199a2660662145c40308022d4a0ccc28b16522ea40cc8b7887f303941a8428b8012057400583491651087e14583f884170a2c1054017802e087a162c2c5043d09ee13d821e8017002c10f453d85164042180c28b06010fc614583f086f70dec10f4539851643ca29bd09f043d14a61458ab48a3b0a2c7f3450da3b2087a282c28b20e513be1458f7089d30a2c7b6419f8516067a26fc28b198d12a614586828933471410f44678516418a141c28b05050d361a6821e88cb0a2c81144599232087a223cac3043d036614580d888330a2c5574411a032087a206c28b0f35102e1458fe287b70a2c78043a785163cb21b6c28b1e75086610c821e85730ae410f42bb8576087a05ac0b5043d0ad615a821e856f0adc10f427f84fe087a055c0ab043d0a1e145836c850b0a2c14341c585160a1208dc3c11f45035e0bd91d080ff01fc00f80d7134207cc08d8a7481af26848998fcf03e6276c7048a1b180636f45fc816722a22ca206ac0d50a0102ee1f1839a80ff007c44d8bc9003e01fc5fc801f0f22300c06b80bb074e07141ed816710622ca20e2c18f01e607d42f78507224a17342e585d9038a27f429a8fd3140907160fa8167038a10343f6845c874f035c05d81f50bde141c2f6859f0f861d141d383db02ce01bc5468f350ad612a21edd12514350e9e3f081f50bda167c53f857081af035c4d040bba24a005405d8a74803f2ca41d3800b043e007c5b843a796522e8c0cc8b708733104c3ac876c85870b0c10f43798106075a147c251073202141ed837905164334004828f054e3d0c00882870096102c1c68d6305363282153c28b074d0a3e14590cd00120a3c153828b1e860044025804f050e102c1c68c9e8817102c66e828f199d102e153829b1c790fee20583fb054e0a3c605440b88220a9c14d840a8823337c1478cd10306327a205ce3f0306358a1fdcc0d0536311a1f9c2710c71053e0c190e700e9005e00b814e8297005c0a543eb802e14321bdc01706f50b7e00b82de8357005c0d543e9802e20b21f3c01710410f7e00b8fe8877b005c66643bb802e2a221dbc01718c1035600b80d4876b005c515434d802e0d320bcc01702f10dbe00b914e82fb005c0be4361802e43d21afc0170cc10d6e00b8fa886a3005c3bb4343802e0d0a1a5c0170c1d00ae00b802a823700942f685ef0b2a046c0e943498802186a13ac2751c3e0a547364275855e0a746f7423784ea08dc15782b319850cc615782b319750b068f48a56852f25cc3d7897883ab005c51581d4846f38741568cfa84171ecc54c408b811629f20abc00b041500ee01d815684170d3c14141f99ebe14f20f4c01703460d0a00ac01502df037c47c40af9efa087a00ac0150bc222ec0cc88e2804f0f3c1fe80ae802b037c45d81f903d205c400a888d11c623e419383fd03623e74899886e802b009c00a816e83f307a406f820b081a22ec47c88e3081e104c46590df111907a645980df11de235c0ccc3fd001105c6102820913f105be04181e1156d037e45d800b043e238c20080df001104d614e8e06821b0a7470040df8c0e1e4403f86de81bb077c54c40d39d6a087a05dc1e91fa2005c0f485ed0b2a17bc0058025179e074c84a8fa90852331c29a90008173059c4ea83eb0eaa11347cd408383c206e201ec1eb0079020600b8bce80f7299c10f403d802e0d441f680810b8e01ec818817101a604d2014c0170412420200fc4010011005e014893b002e007c06e8859126d005e30686090c0a043444180170079) (q (ReplayFast.packedGroup 6 0x43ec70481bf170e2e6c5d081470711029e23a86ed0e061a6c7ef8f19170e44cc012871113de295c4be80a701c62e6a23ac69b0dda3f7c38184d91e322e1c8998711015a27bc4be8285014e01bc5ab8339173611d452b808303c2003c2c6c2a7019513663768dbd0cea026434d8fdf0e0616344be81f3095a38242f78b871742141c26c458d8dda36f433a80990d363f7c381858d03c2295c26b8b9b1e422e1c0d3910d1741163634d86ed1fbe1c0c7e8900d174244345c3433183e60cc22c5c92516550de621883790665161603690348a1f02dc0dd43ab809614f21b5d0db12f90c961d483ab06490c5e6de850f062d032e065836b055e0a54629457d887e00222b9c6e70ad716fc37f45579c6e396c6a188791dc5109e21884268a1f143c2928be8899f05e40eb42e9899e0ba22a7c5510011109e0eb8fa4855b0ab421382b3055e32fa213c4271c15151627f90f08a6314ac5bf452f8a622e921f2c52f07ca0a7c1598e4c87cb334414e83e48a5f3944675829b1d7d147e24f880f10261eec392898101360192285cee3118e3b62284cd491a820a74690428d851a250a22ec1f508b90d261288348883b096c20e41c7990a1afc0e345038bfe1912266cdb70896373222fc1bb02f206e222dc05d0055114e36c843b87360d2a21bc1c313f110960fa800b037606e48fd82a71531108622a8303050d107612b86fe873f35fc271434984aa1bfa196c009069242aa089c11312d50ca6200803c840707d40044153873e359c7278c4b1c92080c3a08152819f00f41c080ce85bf0ca4196897a84370ccc09880c70435037e06f82de855b386467c82ad1da10f9675f829f19cd0f7e24f8981006a30221edcc8918de0a74628439f9c5e0a6c712436f809e253a199c085066504c6691839f055e04c2093c12706de0a741578dec86df39ac14a8e1c86d730dc14e8c40826304c4691435b99f60a6c73542df85be06ea1abc35719b20acc7364357853a0a6c67e4331825a17ba118c23122750ba67378ee7052a3882063ca9314ca031c517427584ea0ba2113c227198a1bc4118c33119d60ab47034227998a3aac378913881cf039c229420b8042004c4ab40d1a2363a02042c085053a0a5470c40859bd20abc730403d807a2dac1ad403d841602141ad803d06ae27e4025835b0ec2002a01ec0d1007a10da105c08501a200f41ad800b05220d5c11881eb95661074519842115dd02161ad81eb06ae021448f835b23f6002a042c35b001647ec1ad81eb010a0d5c22d835b03d60d5c005830f0d9e197c1ed81bc83d70d6c0d4c283001503461ad80d11452002c51e8b1f050601243b08a9881a3077c1ad403d86b6201c01e80d103ea0d6a068c03d01a20d6c00581eb1fa20a0c7dc81ef06b503461ad80d1007b0d6c4da835b03d628dc00582c7007a06a47dc828306b600f40f681ef9532002a01ec22701860d6c005832b007a2c942848503163100f611380c306b6002c16380f5007a00540f741eb946e0d6c005822701ea00f400a920f1566030c3c881eb03df2c14906828301e207bc28e820b1a46044c22a8009053a282c68f41eb946e089c1ad8791241e2acc061800b06561e9400a86db03d60dac592835b0016089c2b5850286d70d6c005822716122c4c4e581670656030c1b78fd510c10d6e01e8b06845747ec4fc4227807a2c1c1b5896a8387002c8fd891e82f7339436740d186ae44940fa879108c2117c2128be6807b00f44b580d10386178421c80151f8a002421f86db164205ec51b91eb044e2c720bdc1c30bc200248fb80d102f6070c00a84390bc23f1436d8b21093207a458c87e31621089e162834281a310e40e185e11f8a005406886030685034600a86db007a070c1ad81dd1566126411380d112d628dc57b8b211a9e2c62113c0150db6070c01e835b093217541ef834b12d62bdc5908b1913a614943f183c902d208ac588806d12a6089c2e1848120690d6e0e185e123ee00220f5c3e50775077636c83df0699070e592803d03c625ac51b81c3165644cc7aa89d3162201bc0aa8afe838700f40f18a3712d61f242df91151fb6274c58e855316222a2c26683c90dce2bda01ec1dd06b600541b4803d0872070c7e2403d83d610e401e83ed086610ea1adcaff13a6077451b8c1f0eaa1d247938b250012137c40083ff028e28640de41dd954a147c00a89b903ba2bfc58e8b190a1602bc0dd83ff06b6373a28fcf2715f200241ff80ae8a33017415245098b5a16ac4e844f792a6163a26fc449001107be0f7829088373b1c4fc4415882a106a253c0350a890a3e147800a8713142449f41538712054a040c0150101113e35f8f8286f702d41bd41898a1e11ac0c4810301fa13dc79143f18fca240c3f287cf0fc2063c23585d9238e03dc7ee4321a1a2275218ec65706950b1634483f08313062407c8320854744d48db918f1ea20a8c162424d8fbe27e20f1c31d03c6020c0128099028e07847e885ed0bde3d6c2ca850703a602f4126844f1332129c50884d580de0f543da44a783c23f442278bc51781113e5e284a7063a078c12689870aa2113c0f08f5b178a27d45e281e121362ee42ec85ed0b2a074c05e859f0106051c1ea89f30bfa1f842c590a0894f07842f685950106074c05e8bc51eb6003c84d831d03c6051c25384df0a261f840c78fdd09aa) (ReplayFast.packedGroup 6 0x15c7718617044e091475f8183072a08540a787630926127c3a18ed9007615a48f342279c263b8c30b8c710066350c3408e3704d632dc1c78ead064a0df20fec1491a86384c22d80090bc244cc4a1822706a607f44be807f0e06086c4d141fd8012116c431805703fa0adc6bf8e5b01221dec7b484e709d61de476f8f390abe43642de900d1dc606cc6c58d850af600344cc422788b6002489989431ba606cc6c281831d7e091471b82ed12c106de00481f51ba505266a18e1319ea247c18584d90292089c63881b7102200220dbc6cb08b6140c14382491c6e42ec0db876a8a07015c07b8037011a116c1798e37079a42ec27387710e4a01cc249855f0992027a113c91f04c205260a48ed91dc618b4709861719ea0c2c48f845b044e31c407b8057093e32e47bc871f0e4e09c43fb851f2176193471b869b05e60a1a113c91f048e384c7718cf5006e247c3408e3721761dac3b9875f0fee3d9412e8e131dc6185c113811906b10526771891f0a06052412e8c708293247c0a4871f04e242ec291451f884a00220a4c45b19ea03dc4318e1300ae185c48f8c830a3e36140a48523848a38da0a4c037011a07f485d8cb70ed60524387451f9c2633d407b8057006e150a281ce131dc6185c67a8037123e3afc2818c7101ee015c28f8d850a46150e28780728a47384c75f8cf5006e1c843af90a71ee6448a28fc037072a060c59690a68a1f124c87b45039d7e384c25982471c6e32dc1ca84fba1ee361226ccd4319ea023476f80fb09b231c41e582471c6d13666a18edf19ea03ec04684d91dc63b7c6a183cb09df092471b44d98c2e18b435384a115590f3602d82ed1b810f2e02d82ed1b850d1685d8e3680ef2d1c250807707960f347cb834480ef01dc32883c90f11129e273869088fb06cc6c2446d86b60d0222dcdd3084f07cc004412394360f3c19840a185aa02841a0800702461e12209cc7d00110de61258e3686bf1564004435b9dc6129c6548ed88567124c24f847d1db10a9671b82d5149a391208ec05d023a0a920c0c181130903561aa80d5059109ce1398d2684cf18bc236864c842f0104049845a83971b9c10b419d83420fba0b1c163033a01441ee40c3802a02b61f182670c3e02b2054c43906621c1c0538b251fb63f3c10d911112d628dc0548413018502a61988707164a10e40539111146e44cc4e981671f9e25ac19d86db16423f6c2098aff1d021db40d884490ea61d543a48f351622151c29d8b1901522c72061caff2266274c0b383310eda06c43ab87d91c4e2acc0e580c31622151c29d8b190e522c7214dc4db009a0362133c3e30ae5086e10d80150db63b247ed829b050a0a0c00880950db20d0c3b083b7123e099c09982f306be1914281848905650a6e2df8015053602ee36c80bb06950a6e212911105363b240d9851d06f10a6e888842506b6109a0a9c29b02a50d6e14885bf0dce0d24185421b84360d6c269c30b086b0a9c0de435b802a1b641a5865501e60a0a10dc0150db20d2c32a80f31fb6154488886d908ce15042ac87690a7242dc21284350a0a086a183c5511e4e082a0f5c34f03d61ba440e42b386160a1418384e2846b08d41ad82b3053a335a1b1c3630dad07660ec859c899b0ff419844978336134a133d1fb0832247a06fc0df18ee3ba424f8eec81bf037c63a84a11dd5037e24e826680fb01f406f44758dba0d2a238c4ef001511667448ee30d523b9a0f8c1f11f6d10ee033919288571acc3608e8887d306e40a0909481cb1854072435d8a460d721cdca8f1749076627d81d8866300f459441d18c661a420e4cf5f07ce150c0d54181830235dc1cb8dfe83030e341c58d5c81d308ac48f40e5893e18bc28f864e81c3025c04982bc81b71b6437d801501e61b6c18683190302036c07480e101ca10ac0e8837d13f20a4402581e900563d3c2b18f5f039213740a3801f06aa3dd459c430182f627e20c0c3e3086105ee28e829081e70d4c0bd40e38b8e0fb41cd40ad8b7e10ea053c69b1fbe029c0569133143902b605380e31755003e3888f19010600940f0800f1afe02b4142858c81c70cc40c0869b1fbe029c68789391e321c445e589a300de0cec0718a77010600940f08179001e143c6bf80ad18520c041f440e3814e1a6c7ef871113463c645e580f301c611645f743318d363f7c05384710662268c19d84751796029c34d8fdf0b7a441424b4475814e1a6c7ef833113460cec23a8bfb1fa2078424bc58b14ee009c5bd4475814e1a6c7ef83311346287c2c54331899207cc25690fb1c12465c5e58bef17f6125c2358147099a0cc40df44719756029e34d86ed0e063f7c05386bf0d4a1af437886490dde2e1c2de8f211e3212b45cd8dbd12fa131c899910513de295c2ef8f370e9d063678c8f9f0a6a31f481f40a7814e1a6c3768fdf031a0e266bf8f1923f210420c6c6ed1b7a1c0c0c68ba10d363f7c89989ef0afe162a0c6c7030d361bb47ef913313de16cc0538fd11c1231f40f0858b04f625f42838a5707a636f40b3818d170e3c845cd8b57109e1fbc2c48afd0ea906362d9806f1e6a1d2c38e8f2f107211c42c486f2814f1a6c3768fdf0e0611d40538dbd0cea44cc01289ef14ae16cc0b3838912fa0ce404d84d717363c845c3806f09ca1cec3a4858b07a606321c4c69b0dda3f7c38181f3095a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab413240e188b61164367897a80fb01f475f8055089a3a2204fc2cd05960a4203ec03918e20154744802b0d02096411f84591c6e0b5472282710f0211b201dc00b008a081410b8093075600ec09b909d200210a40ef81d480773ffc0f6807c807300ac070845b008a00e401d8ffe80730154340802b04b61164771809f1c6e038474480391cb60b3c339829108b6124c2598ed90c2a099c8a684c90755038602a803900560384072c2411c6d03866a18e5b0ce600ac318817b12c500e6015809f1c6e095c01c409f848200aa01cc02b013a0ae467a80551d12027c3b585fb01c2350c07c808d0071038602a802b013a027c13887811d120b5475f868110063b44220833f04b6116204fce890c623afc78b90bb1da2200c6a1409d805601143b0405580560154047c25318e101566e9806d0056023c11e8e37056a116c10182551dc6027476c829b00a618a467a80551ea20acc255809f050e028e51f800880ab00ac04782b508b6027476c829b19ea080c11e8e370992028c17b80548147116c2a78286813f0b1c17b8a3101ee350a04ec02b011e0ad422d820304aa3b8c11e8e370c62185424f809d0992260446387bf058e204c143869b0c990276015808f056a116c12a8ee304a23afc11e8e37205633d437880e4811f00ac72d825104a6095411e8ebf18e23b8c71b805905c2010c86287710e4a023c76c849f1a960a9c6c2408f995200aa02ac09f1a8500e601c802a808700ac15d8279011e33d201cc09d014600e4264908b1db100ee89980088057116c015803b008627e448f8dd300aa31c48fd805d02320c3476880e11c6e18c47448e131afe160476c861d04261d743b382710fee3c5c75f81a1023a124c25c90bf1dc501560708e37008603a402a41198056010c85989f881c300ac02191ad13f10156021891f1d1200ec7098e4515f6053a021c02b01c20c2c02a83a700850156318862d00a9010e0708cf50076384c0218ee30492097c71b8ebf02321dac3af909704260e5476c8da11b09046675f802b0292384a043cfc71db1010e0218c711c2643643ae827100561a0408c80871c6d046641a82eb02b10386070804318e200ec0158e130d0205040a782b70eba396c1f98e3704923b8c3168087848a3afc08c80868283116c28f8287001215442a0819e81c3384c0218c71006600ec015845b058e0bf417b8e37061643143b5875f029e025476c861d042a03840fe8ebe81c30b1c0218c7100560bf471b90c505ee1dcc3d68e5b0ce60f5c12f8ee2812b136c026853c808700ac12e8ebf00520cc402182611dc5010e3408118807700ec638804304ba00ec638804306f200ac76f803b18e2010c744891f0d5e27e41318e131dc60104070845b05aa48547ff8493050a458202ac4ef1dc5010e0218ee3007631c40158ebf00523b7c19886af04c23a22021c02b007631c475f80291dbe1a9c198402980ba384c8918395002a361402181410052085c185403f9d7e384c1098f65041e3b647718395096e13ea01dce13006600ec744803f012a092402a8e371d7e057c0fe820e82bf384c015875d04e205261408158812b3b7c3408ee322d2185c52040558076097c744403f80763a2476f802b007e0e9c70982491c6e00cc72d830b00e2015412f8ebe80e30b8486287710e4a19cc02c807500e214542968dc8807f00ec7448e1300663b7c01586811dc645a430b862d09421934407875f214e00fc72d830b0b0e38dc12291ff1d7d00fe28f845b05ee1b34143403b80da3b7c015868108b60c9c4fc803b1dc61b446438269208e057a01dc03b00560c9c4fc803f09d238da01fc327123e384c76f810900660484249849d1db21884026841308fd00ee193891f13f23b7c357810900560a9476f86af02120c9c340830900760b6476882cd1ba500ee76f845b12ba1b443348d7f23da2562015ce131a86052401d8e8913f20b6c0158c71007e3b7c27586af23f63cfc3c287811e721fcc2f9908e807f350c01d802b18e2384c0a489f9012a0a1401f4055830647f201fce89029e1d7c3c186ad1e7d00ae01d8e890292384c113824b005601540308e3705ae1dac3af803f008227e404a845b0a9e255a015c2270292010401d89f9012a350c74481710d0200ac367869b049e098c0048e371d7e0c1c22690c6849700ec34086d3044f00ec7448d430d02116c1138edf020213ac35785011321089e0a4803b1a863a2416d8e13044e093c1258ee31d7e185c115844e844f052401d89f9012a3a246a18e131c6e016c16b876b0ebe0a1401fc2131db2136c2599020807705246a1803b18e200fc15b8e5b1ed21de453d8247068900fe340803b18e205246a1803f048e098476f91691c6e435433991fb1cb500fe01d8c710292350c709845b04c2097477182471d7e185c71b8227041614e42c08ed9007e32dc1c09122844f350c71b8ebf0292384c26d8ed9007e32dc0fec39522463dcc6c2403b80da350c0a481b71c2631c40fe80ff1dbe00ec15b8e5b1ed21de479c814fa1b23b8c6c582131db100ee0a48c711a8606dc0fe8dd30366361407f8edf1c2600cc02b845b029e3b8c01d86170c5a0a1c34d8009226607842a88f550a820a34810806f068e3b620a7c25f0492362c75f8e371db20e54738403b9c26350c0a48c71036e07f407f8dd323f606cc6c28edf0066) (ReplayFast.packedGroup 6 0x350c0018e37005e00ac67a8edf1ba62c5476882531c2600dc7b2875d0eca09c4397825d1d7e00a44d880070662149c0524031805e00ac67a80031c6e016c07b8c7104a600047738cf51c260c2c01b82f904c209747718ebf007e1d7413889b11f821c54768402f805633d40008ee708b600bc63882530616103417c8d43050e03ec0d2402f805633d40008ee708b6041407b8edf1a861b24254402b800638dc0008ee708b645cc72d8dd3005631c402c802f1d7e00ec019825500963b8c021862f0a7a350c0d98f311b0a1dc401881830e4a01d4249849f00d100ce22d8dd3005631c4017803b000638dc75f80011dce384c13580330d8e10842548ed11a860e8c07f8ddb1dbe1dac6c5875f1db2187402e82148077000c71b8ebf00b2000477391731cb60aec709803b1dc601546a18b151da20b741d182230ed61d7c2b3805d872a11f202ac73101fe3b646c58ede805f097c0158c7108b6094470980331ba6000477391731cb6000c71b8ee30076010c105802f03661a6c6c28287058e20d43b5875f214e0e3c1c08eac808700ac63880031c6e0004773845b0992153c14384a9058e350c28580ff09b63b7a01dd0d90eba09c42fb883503ee350a017c0031c6e00ac6388dd300023b9c8b98e5b08b600bc76f86c9007643643ae87670bee1fdc6a18f07092630aa01dc0011dce374c0158c71005e3b7c36480031c6e116c14384a9058e350c616849300de159401cd133143500be0008ee722e6396c0018e3708b603fc2508d43162a3b4416e88350ee61fdc7838e1307560aea015cdd300060004773802b0d361b1c004855104ba094c7718ebf0de23b8c71b862f0082000477391731cb6116c70986170aae2c5429e803b1da100ae6e980011dce45cc0018e3708b600ac210825d0952094c1308ed11d7e350c7098ee308860e8c30b86f11bb6155c3b7802f0f420f641be91228057000477391731cb60aec0158edf04ba384c75f80431da2110c01c83a31a860984014879f1dc5010e58a8d4304c23b8c30b86bd099500ee75f8e1305ba00e41d18d43044a00a410840399c263afc0fe8f48805f072c053402b8576000477391731cb6116c0158d431c2609742fb8f491d7e1d741ca82131b0a3b6425990f68057017418284f914dd000e0008ee7048e31c4001802b0d9208f40178d4301ee33d46e980011dce091c63886c9047a00bc6a180571c26092477190d90eca1c941228ebf1afe02d40d98d851a96124c24f8086805f18fc1fa8695061500ae00180011dce091c63882ff08b63b7c08280ff19ea350c6e9843b059a09144a98ebf08b635fc0d98fbb03c22aa46c24003836e0004773824718e20bfc22d82870d923b7c004810501fe33d46a18dd303c210ea000c02b0006000411e802e8003000c015823d0002116c744804300720b6c16782d905be350c72d84711da100e602180391dbe3a24357800300561a0422d803b00cd010e01c90ae807700e476f86af000600ac120823f048608b46388ebf00ee3b8a001c0391dbe38dc0018e890d5e00bc01d8c7104ca038402180391dbe38dc0018e890d5e00bc01d8c7105aa1a0422d805521de396a02ac30d0da62572021ce37000600bc01c8edf1d121abc0008d4321aa0f2c339808d1cb647ec67a403b813a0002017ce89000200e476f802b0d02116c083810102120cd40e68cf51a8631c46e980930756017412d803b0da20a5c4f881e105ce3ffa001c001005600bc0018c7100723b7c12a85c906b500be0018c7100723b7c015810501fe33d46a18dd3036642446c282511cb600c475f818300e1000e129802a800300e476f802b000633d40008107020a023c7444001805600bc63880e5005600bc6388253000633d401c8edf1d121abc16a83410f0a1e0c53d85fb05ae0004751402f800633d401c8edf005600bc02a8e3700863a2435781210142124c24e84c900d33d4476c404380560ad40218e5a80ab00ac02a823d1d11015602a800300723b7c015868108b60c9c35782910a7e0c2403382d91da2073c6e94067a21e257202ac00319ea00e476f802b1a86023427580fb079a38dc1208c7100ae1dec72d82b51d121abc16d91f50bea466a001c02b05763a2415c8e5b059e19cc01c8edf0d5e000c63880551dc618b412b82411d7e38dc19883f30efa1e0440687ad0682432478883d10a2a194202ac25b0055000e01582bb1d120ae472d82cf00723b7c35781091bf20d0400180070f0a1e0439183f300e638dc25082431dc500e6015868108b60154744803918e2374c03e810301fa33d46a1809300d238dc11f8243013e019c75f8ee308b23b44220862d05b2046415c90c91cb61e043398f4d0fe61a1c13b84e71c9603bc116837c823300ac0348e3704863b8c01c8c7100aa3a2403e80fd1a86040c67a845b075602542648ed91302185424f8a5a80d300e463880551d1201f40818cf501fa350c015845b05aa01a41d5809509921ee4285406980aa3a2401c8c71070600e463880551d1201f407e8d431ba604640e7802b020633d415c8e5b0ce60b5404981b708b60cec6e484e7086242dc19e8069023a179c2ce844d07663afa08ec093039e0cf421e83e1036635fc792855c82330154744803918e2391413887810a9a3b42070c4451da101f60db803918e20154744802b0d0201f407082431c6e)) (q (ReplayFast.packedGroup 6 0xb2432d808d0afa0182002c00b00ee159416483231fbe01ac00a86d90696038c32d86e50db6017c040801b07c6326c2178e27045e007401b81bd0376477c21e8004806f002c7138015016a02ac1da80370366036c0e94037815602d41da8e27030206e40fc825705720dec01b831e8037002c7ef806b002a1b641a580770aca0b24071865b0db6017c00484530b3e004c1be842f1c4e0b8c8ef8cd301d6006c00f8a1b168e2e7c5c685d705c9006e26286b907263622009c233230a3dcc1c081bd0036004c044826b057609b2040c00b01c61b6c00a81fb08620fa405d83e302b501de005806b002a3f7c36c834b015e2864040822f010a10c405d83e300ee4612042c00b00d600547ef86d906961b9432d86db010a020400e8355045e42b4057808d03ae0f8c0e5408d801611e47768e8f1dd21afc07583748103002c7ef86db002a1b641a580e3143201f48568080810f002c5c3408580163f7c36d806b002a1b641a580e3143201f4856865b0dca156c00e808185120a4203ec893037901de7b981bc80e33ac41c58e1680d7002c004806b0806017a035c00b00ab015402f406180161b6c02e8b3900ce01842e986530ffa01ac3f18b8480d7002c1ae906c80cf002c5c8406180162ce42358b8680bb002c5d2404b8016017c02a86db0095015600581770011012e00586f7002a1bec24381e9075a012c05a80ab22fa005c0d584c10862075c027c41d032600ca025c4870096368c0cb81be8097121c0de813f02c500ee1b2800b8096002c01d91fb1021012e025806b001627e422b8a98809700ec0fa806b03de06a48ca82f508b9011604b848e80873494294403f9a8a1a946a0403b807600fc004403b807610da01fc00b0a3a002c02a803b051e11840f6803f0ec200440278761050a01141fd403f939e10044ef403b80aa002c01d825302ae00241478761069e08f4025804f06de0bc422a836d00ba054c66a8ce919460e4c4de403b801200ec51e8055002a002c0de91fb12d206e401f820b08ae11540678085065a282c82b86d9076e052a01dc0150016018401d81bb23f600fc19683430db6057484a813f041607a4096812700860d5201dc00b06a6019c282803d00aa00247b9803b026a11440408a0b0109019e1a9800b05060c2a030c1b302ae0c2a02ac06102ae002c03580dd001601ac18583f700d6002c0048061002a06e422b845500ce04d4199834300aa07aa035c00b00d31d84025804f0379018600580610601019e22a815700160ccc1a7836721ae186c20f8ff680c3002c8fd843503850176505884520ad016e02d8e67052a386a02dc2af053a37aa007c03f0586003c02d805d007e0184161400f80ba00fc161800f0aa20186004840302ed003e161830b13f2017401f819914360a2c00485e11e32086c0c6807f001e0f3c09a825d019601bc5e4400f9e32286c2168b97170a2a2c037800f14a50076246801c80bf017c198405d866200fc02e805f964a1c1c583405d866200fc161805b8436029a021c48d1f6100fe2128439002a0b0c0f8830b13f2002401f845508ae077c0d98333026a010c19683430dca1b6402a8a37022645d40a5918680ab0e4c1c88d5f053a354a021c36713f100fe54c82c280770e141c8810d1bc500ce01985b91af900de841806a806700cc6ad838d1bf900ce1cb8a0c806305ac017cf552266250c0f1855112fa0dac4c3898f129625c487081b10ea6194c5d789990db6069c4d18faf037900ae0688e288053006c04483512289001e664829f1c45000e00c895304a6102c0e2830a8003000c00380090052116c89989430aa2263c0008ee71eaa261c01585bf222a3f6c3b489950d9225b481d83c70fae26643a491b9054500ae22d8003001200a421c91331286001c0f1894b02ce000477389a307aa0dac4b88ed1073210cc193830f049900a600380090006116c0b5897c800f001c00485e1000601fc0db80a6800f116c003800900061e44014836b1da100a6003845b00121e44001897d0bc201fc2df80011dce10c4219839d0dce0b1c1818319062a0c3c0b88e891a8638dc72d8291066e016c0488017044616743b8863d0e6a129c066400780560022001c009000e000c74480011dce116c89980291a8603f407c8c711ba633d402085e7036600bc34d86c50aa23d5477182a3081641040448ed900c2017c30a8e37047202cc37686f1088a416475f83b31da100be01780291a86374c00385e72266000c74480f919ea03f46388041000e0004773845b0d220744315863f0c763b8c71b805f1e121afc0448773092612cc3fb8ed90c2a1932017c02f00023b9c0018e890052350c07c8cf51ba6078400380fd18e206dc899817108b61a3429a8f210d1e102c1a5910913f20c3c7688343014e1fa2017c0011dce000c74480291a8603e467a8dd3000e179c07e8c71008244cc22d802f0a823c84044805f0c761a4a017c0291a86374c0f080c6805300a4015c1e11ba500a600380011dce13e4001845b1eee22544fc82910126374c2f3872d0c761f7c3484007836e000c74480011dce116c76f81070202042467a8d4318e2374c049916f1da200240f08bbd213a0c4434689f904b63b8c21587e8800706dc0038c7104c2000c771400780023b9c0188d43060a00ac67a8105233e3b7a001c0311a86000477391a10062) (q (ReplayFast.packedGroup 6 0x1e600280150dba11d4043831d04660b1413480790ab9006e13d8015036606d4488910904b2095c7dc834b0d9e15dc31e90350762006c01741af928e101c0d741d5837607540048005007a100c34d857d09be03ac0f280090806254c00241e5873a36c46da83a9075e36bc6cb838b1b1a096415c82571b72367c6dd8c290ce2184c3008ca683ab0024002803d08061a6c26f80eb03aa254c6d8825704b208fc6dc8d9703ce05640dd82b91b3e36ec36b86710c2619e440d870d04fa124c0f28b0e83cf03ac0048005007a100c4a981d509be36c411f8d9704b236e4317869b0dda01ec15c8d9f1b7619c430983a50cf107560048005007a100c07589531b1a0e5c1c58d4d198236ba0a2c66b07ba1f6c2458144828331cc76d849f1dc9045e6218e31093e38d2016c4bf005a00ba084c1e70661017e042807e806300c44b8805f03a900c608489712266250c2f0803100fe075404286db078504262f0803100fe252c8888084814316f4017409f9e9600ba04ec1db1f76170479581bb01260fe40774045828201bc0844019803200c404e8045011e0aa408b408f93f204941854019803202267aa802e803303d424980890552011404e91330032071429b4089808a02742a089f9061602244a94045813e0aa408b81e3014200bc8e585410aa2011423c808e822f07cc89481ba808b011404f82a9013a1b1c20d40a1808a472c04e85410aa2121c2de84bd22823e2c026891e808b150402281f32279011604f82a90a82078c022409f8a8231f404e830b0a82154404f9041009a121c2f1409f8a8217a42c88df7097a00bc04e89f906a6023c36384fc813b045c0f191330142027c2a0855118fa0274790902d22aa00bc7ff808e822f045c04f854106c5045e05081ed03d6045c84d41eb83da028404f854106d207aa0f6c0a1013e15042a883ab03d6094c3ba8541013e02842a883ab03d6094412980311fb600bc7a8802d0d9a07ac7d3823507ca0d5c29084490de205320f5c6d1081a0a42005c00b0a89079e005828a833b002c0ce41df80160e6a0ebc00b062d0756005897c83a3002c29741ad801606b20e6c00b0771072e005826e8393002c28d41c38016087a0dbc00b058106a6005831a834b002c28841998016075a0cbc00b0859063600583708307002c237418180161fa2064c00b019105ee0058aa082f3002c8a5417780162ed20bac00b144505ae0058dbc82cb002c2484163801621f20afc00b11dd0576005828682b7002c0fd415980160fba0abc00b166d054e0058b88829f002c525414d80162e3a0a5c00b171905260058b8a8283002c4ba413f80162e4a09ec00b172d04ee0058b9a826f002c4f2412180162d3208ec00b1729046e0058ba08233002c5a741138016279a086c00b1739042600589e2820f002c4f7410380162d52080c00b169503ee0058b5081f3002c21940ef801610ba072c00b1575038e0058a5481c3002c52940df8016293a06ec00b1489036e0058a2681a3002c52b40cf801626a2066c00b086102ee0058baa8167002c58340ad80162ea2053c00b16ad02960058b52814315440508f551ea200bc1a9809f0a82094c1c3808e8143027c2a086d6813f188c04f8689040a0d2a04fc54104aa1b4a04ec35320f9023e005802d0866037c21f8516808b011428040898aa227c4205407d80fa138403e854921ee06f2043c1710dae0d84369407d995208ac1a98505001d01ee03586db00f606f4449828912a60a4203dc01507761bec37b81bb092e06f2017cb110016021c044807b226627d403e8bc90aa22d7c4858f27005e078c52e91f30362009c4db8327065e0cd45e08acf03ba16d41518faf179502360f381e280fb01f45af40858016029a03ec08700fa021c042833b130e1c0c7e78bca810b021489989f5010e009c5884085801602140534089810e178403e4085a2222972040c00b0a622c1427f407d80f61c1c00484cd16bd01ee5ad800b170600241fe8b0a80f3002c0fd8627040a3ee42db80d7069501de63584d1181d01c6055827f057901ae2b8868b00c300541a1405f801200141fe803c80ab060c8e08db2809704ec2b48d6d029a04f47398fb906fe00f40569044806f059c79a401d80b20f7a00dce9118b2127c746400580163f7c002806b002a143420886db073e43dc028908d03d10016002801d0016002400d8b74803b002c002870700122de400dc3fd00bd001600580550016006c7ef86db1672002c0028fdf0b86006c03380150db20d2c32c81750912012c464906d1eea1ff40a386530ba611a425d856100f201ea00dc00b000a23bc5c58fdf003601840ed89e9003a1b640b2803680c3002c00d80051fbe23bc02a81b90376012406986d9076a00de0d1834a8037002c528801b13d2059c0028fdf1716007600588ef0db21b6c5ce805f0696176408d81748037002c7ef88ef0db2038c1a540058016017c00a806b1fbe002436c834b00ee0b242b28005003a114c62a8595077e0df400d8e270476002c1698415166d0076005800500ee15941648fdf00d6005436c834b0cb61b9436d805f00121bf41f18c9b003a02d40558037069202340eb8179039100de0058181099e01c200ec00b1fbe1bf403580150db20d2c07186e50db601f400d83491c4e0a24185401b80163f7c36d8077002a1b641a580050aca) (ReplayFast.packedGroup 6 0x332407a805900e501960008c110f821c9c24e82b1020a09240328dde80eb001c00e8043005601dc03a830b0062057407b82f701cd01de01580a3000e0c2c000801d005602440ae401d800e010c01f8001003a41ac66280090aa600bc24f805f99de0ac4706401d8056010c01f802d013a0022003c009003a00fc02f802d000e000404a80430056029401785550062057416382f7012201dc07b809b1a7a231c68c40a5803a017c003802b008600fc0528cef016200c40ae80f705ee34f2058c03f005a00ac09981ce814b017c00e80070086127c01f802d005633cc03b80a3826606ea03bc03102ba03dc17b8d40803b00fc02f802d012a010c01580090ab2154c018802f04a201bc08b8141225e3af400e8eb880bf095401540078056095401f8001014602540038043005600b402f817f028232b4163807702b9028e677829f1ca9025611e802a80ef04cc114405f9cb20a7c6794043832200ac6078001056230ec12a8c6f00021ac4004802b181e0ac461d823d188600fc635861900ee094463280eb0de20d644068271008605742398fcf17bd010e16382f7216a306201fc02b0002017c0218009007e303c0c882b1187608f412882551886319463780eb02ba0be417b8c730d3a047a01fc009008600ac02f8001007e0254185823d04a2095400383e519e603ac0ae82c7106a1dcc3fb86131d561ac41ac4095807e0024021802b00be0004048815d00fa006404e80950b7a154c261904b0d9902567e3809380220712048c2c705e60be417b8cc919ee325433786310f1e42ea01fc009008600ac02f803100020ac408280f70122025411e8251012603ac0ae82f71a32016401f4095874e039a049cd3504623aec17b805302ba01f42a98fc6807f0884004802b00be0004075815d058e0be417b8d1304aa00fc6a086f12291024602f8001053e0024021802b061608f41288255000e0f9472c805901d61bc4358820702b9022e07f81051929010e048802f0086017c045807d09b600248fd80310196049c037852d0071024604584db0335010e04580091e32010c7a7408b995200ac026805f01b200c4065853d026203fc093822903663f1c045835300023d4c13a800901063c6c3588a90811712ac015805f0146057203ac1330115017e02f804d00a2109c0df405f80be069c0cf847a80bf00ac213805f025a06ea02fc4270bd6002202ac6db0109012e260802e808b024c2a8801903c614e407640358aa60022015c13d00be03a40f2802b0486011404a81a1005e012c01a81d52055012e022813d03ca00ac1218095034200bc074805f03aa0eaa01ac045012a07940158243034200bc07481d5008a3904139809118ae015c02f803103fe080404a813d03ca00ac12180e902e206cc025813d008a315c02b80951d0600d40f2802b0486068403a823f00a9012e62b8e83006a118c743871f0e421c2c3dd804b06ed025665481e4808b04f40f2802b048603a402f8031008a025426d829b04e603f4052402b83ce2ecc0f381e503d607b46548e871c52000409581e501d2017c09e8e83034232b401782c7016200ac1d585330f8d07b60f287b9027907ae000812b03ca03a402f8031027a03f413980950f7201120f3d1fb02790796115813c83ab151c00440e981d204f43dc81d480bf017c87c80088257315c1498c4880bf0d7c004813d02563b242f080f500bd015602a8e7683b3395424e8e56827b00241e2813c83ab32a401641a7895a00220cfc711001104f601882ab0522025e04b8284808b0114000829323f63122052c00105420a4c8158c48808b0ce40228009014a012478c802f00de00e2024c0f50a7214f489980491436020c03790b701c33c8401740a5808a002407e8339066a00b40ff8d3d1a82179c24f802f1e321dd4260814b027a120c89981e11436038442780a4808b03f419a80f5005a153c29c80090032154c89981e3005e069c85b806f008a34f42358112828b0b1c0e1854f001200642a981e301e2067c01781451831073e6178dd1093e37320d0cc570ea23a1a0cece59093e39520cdcf4b001105fe185825107c9050600480eb9e4e03aa078c0310032031a075c0190aa203ac1e0913303c63d5401780f11ea209aa078c35301e200c4075869b005a045c36480010282047c037828d028b350424f8d3c823f31bc0bf8c1881d70d4c34d86cb0d8e002400080191e4e02746218c7318da19bc86a8c1903c603c204ecf270d9631f42a883530cd200bc23c803100de006489981e3051a03c469f849d1a79006e0048005007a100c4a98009000a00f41fe857d09be03ac00d8e79013a03bc0358078813b0024002803d08060ff403c86d900f6006c373879d00d603ac2be84df1cf2075400a80f9039e13b409580151afe0d2c162855c80f343945bd401b8036075403c819b02b20014004803d080606cc03d407980360024002803d0afa03ac00a807902b202741be80cd1cea0e346b7407987da0014333806b00f2006c0ea8009007a100c00a811f2212086403d86db0dfa0df427b84111fae02ac24080ef076e05140ad83b503b1047e002806b083501e600d81d5000a067403582570835006e0ea8009000a00f4201857d01d60f8c00d81bd143201e40d0825702b6390c20d8263023e3ed203cc1bd143209ec1f080791f721b7c20d861f0395)))) (q (q (ReplayFast.packedGroup 6 0x1fc07a8001066209ec0108f5d004e00dc5fc8327005e1b7463e85b5069611dc79085ff23a2197400b817d200e06f434b814700e206140088584806b2d1c0668b7906620df42074033805e1554018402d8aa600ba015c547005d007e81686db002300440da81bc80230044000800f02b240b47a885b70c5208141a5801723a1004633e8f510c5240b4102834b0912014c2db86db003e003c00881b504da08bc11986410c7e063410280010d9e071c1be80ef0662334c0de80ab035605d401d844b1d6d00860918196803f06d400082bb037900460238dc70c4a15d427a8c7d0009003e89980048003003c03480010455003e0008069123d000e32b80f28003003c00080030615003e001828305ea0d4c00082ad000a0004012821b010a0602001c435000347ec0018011003e003c12a8253006600bc0108ca90001007e0018011024e007c0108253007e00bc7a88001805a0002001c005000600ac899812d0436000c1308253008209740078275026a102c29e80850de2403429d813103c23052015c001043602140844003825a0d4c36580051eaa15440f18045226603c40179021000e03e40018c1b0a12127c6a340219cd23be414e8edc803f0954093401d9fb60012008c011003a007c2a8803d005e00c429685072266008403181090001008601e802f002200c4296801d003e154428a8bec803f007401e802f002200c4296852b0a0e007c03e84dc803b00142838fdb007a00bc00880310a2a148489985ef03c2007400c89f702a6297c5e8916b16c1007689985071fb600f4017801100621484296814b17be286c530806f02aa2d8a008c54b007a00bc00880211ea2095400e812500690086017830b011e0004065849d094209d46a8805a803b000400e83db0056127414e8e64802310642a58369007a0a1410485070022008406a81f31e05010e1ff8000806732a4019403f84aa32a425f403d800a141c7a5403384a6095425f40298a7600ba011c5e10009006e07a832706a6032408840138b6208342b7400b8e9212948058184801303148df8a8b06421f74220873f12510016021800b001200141b4806b1432141428e89f880170014021800906d201ec148891f00d6024c3b04009808600140188015007a01ac00d86db001201ec04c86d91afe02ac05a834b22fa1b9432a800b0baa00cc04081a5004600a40d586fd007e171c00980ee807f005401883e71f7602f428c85f9064e1b3c5ae83a08053008c0218005007a01ac004807b0db200541a586db1afe45f432a80330dca02d4055803f0b3a1bf42e3815b212a254c27b83e900520fac1d040238086001401e806b001201ec36c801506961b6c6bf917d0caa00cc246863d004500fe0218009000a1b6400a834b0dca01ec05a86db0b2a16643f581c90372368c83740338dca02d405580150b86068c81a8017076a050c0c9841d01de05d4019400b8086001400486d9002a0d2c32a86e500f61b6c6bf917d00d600f40ef800b01f200fc2e181a3206a005c0a1804e807f0014021806b0012002c07c86ed0d36006c3848843102a005436d810d03be01ec6bf814901561b64144834b0caa45f404c8031005e05dc8868eeb1cbe184c789400b8036001402180150db60434004807b1afe052405a80ab013200c41da81e9005e05dc00585a3209a04741f584f68013001401e80090802010c36d801b00d600c414180fb0232134c01e840101ca0cac2d080990092040401f87e3017a07347f0802e8093003c05b87608087010c004800500920ca40534049808600241ff80788087006c0218507000a2fd428380050932021c0b583690062075c292815f0779010e00d80430062111c05781d0808702ec0b7804900ba001424c816b0bae16ac2f281d10ffa076c329810700861b7401e88290359010e2d58005093205ac2eb85e5100a1cfc3ff87490ffa1f343fd818f02de0d2c36f803d00860f4c1a6817b00ae051c2bb8c13030a055c03780d7005d015e0de8099015602d41da8057005e1394889832716da04ea02bc5d70912087421184690c76471c6ce813a8093010c00281b91ee6034c053804906960d34144805701f205ca02bc1b908be03bc37486df0aee0582024c6dd035a06e454a805c8087001430f831c807f14942eb85f8806b04bc612402d989e0a744248ef48057322424e8ef6803b128424d8c81053a3132003c007036e06a2003c2ef0351000600086270002119c0034001800e00fc015801d00020bfc124802d0d92070a000c02b000e00748b980350002049c096861f008500060158007003a45cc01a80cb007e000409c849d005e08a40948663008700ac003801d0d8e18cc01f804300123e7c348404388ca0d8201ac007007e00b4015812d028a00748b98001019609d408a8cad0271007600e91fb000d007600e8007007e00ac00080cb05d20a64004803503b2027a01ac0010d3e00240968031006a00bc2a985470092000434f8009005e04c41148f2103c22a4201ac12d006201bc0ce86cb0071007670a8de7000200740158c3b0492045434f90ee803b00fc70680011bce30ec003802b005a09d424f862d0d3a00bc189880d0fe600d433981c3058e1a12003c01d008600fc0038c0500560004185805f00ea00b411b8c11093a1f04393806500b2022c073805700e5016617b824902ba) (ReplayFast.packedGroup 5 0x7c00b8a64803f0074012800500322f4a00bc005007a00442908025003e06cc0189135226600640048165002e04dc09f840521c1005e00481b1002e05c40128099000a00f48998019002205b45048adf00de05540168bee804b007c0d98005007a00c489a80992266004428a8039018a00fc01291bf00de1f743ad873f021e01140898041830e002201fc01d002200e40628005007a145404c913302f22bc439b85bb140100e600e8099000a00f4015803914c6168c0088515094500e600f81b3000a00f40189135005629aa018c01d05a100968df8f8f2085007e00281b9002e000405a8ec91fa200f489980111f721b7c24a801f0c3e015c0e5401780020092008c005002e00c401c40038006004201ec089002100c601880108037006c0084037807a0042017c0f3002100b6023801080570234008401f807e0042003c033000a00b4008802b003e001c017891e800f389c003402f809a01546e34007800a00cc01b9105005a0044017805101f2001c15f804080a300cc002802d00521a5a020cef10d623bca019c6250a1e06f40268032803f007c00ec04100a20072001c6dd00060d2a028c0011afe138c31280590af2143c028803700a50166000841080a700541a586df08a600d437281948033006400840398bde0012010c6cf0021005e0278004801b013c0104009800a002400680c3166500360068017011a001200bc01701ba0e740cc8005002e003400480530aa2006401c8089020204840628320802f00340048053000a0f240468019007202245248a8b16cd00360068a4900b20022006c005001200e40e0839d001203340cc801100a63f6c28380a7067623944708001002e1b6c5b28b6f001a00a45b38af10e8a3d74054400d879205a403784f30fa612d40c580bf018200342044009800a0024081805b010a004202dc053011a006404480dd02422a9c02d400980a600140428011011a154400c8a4902d62d9c044800900b700c402785ee804302840104053801e278201cc04f1d91003600687a6806735fc17d402592a60042010c0330be100460028039015a008400881e1010600948828df722223f440a380990b2a028428381d300de02f408584d50e721cec5fb86530e92144c8d98bdf168e1434543809700a62eca02cd1110009015e07a8bdc80a703d40ae40318ab200c2027c1f3006101262d183f0808f00040ee40458bb20622020c00104f500fe0008536807b000403d402f896200ba01dc659005d00de257802e806b122401740239516110c05c4021804601fa00bc001071100460568b79006a00140618a75000a44cc50d8c1f0eaa1d2401a80150bc2)) (q (ReplayFast.packedGroup 4 0x4400b86db00321f1400d401d800a0044061801c8007135c001402b86e6000a012c33b0005008e3568002803b007459d4021803a298a00fc01d00cd006e00e8b18803300745eb4017803a2802008c0850005002e30f803b0695000e00b803700460014899802b136600740018023000a00f4008801f0a2a44cc015801900de16c400d8c7d0b6a00840a38015134e002c0c287d70e963cbc7c886470dba298c01780c71fb9008600e85b5001215ec36e803309ea010a00dc0030046005c002803d00560074008806f037a29dc5318a6b028e0f547fa4003803a001401e9133004600ac06785b1002201bc0a7801f0a2a006401280e3005a16d40018f910c8e1bc400587d70e7640ec00d86810041000e00e8005005600f400f80232266033c2d8802d0022058c0a787c3031e444c00180da805b00740a7801101be176423580490ad9009600b803680470074002803d003e12140088023004a16c40b38a8b0f1a2a9c1e08647001206c442785cf029a1b842b54025804600148998106804700740088005007a007c01180c5226628048df87dd0eb60102011c0c50a2a01bc2d88022803f005c002803d2266006400f8037001206f40d88165028e00945048ab917dd00960a381370b62060c2c1401f800a00ac00c8a64802f00140158019004a) (q (ReplayFast.packedGroup 3 0x7200bc005001e004436d801b009e004c59080230011003e00c800f1366001400480170186004200bd13313ba0704066837d00420092001c017035e000a012c0a90005008e01380028043103c001401f983e000a009c0250007005c00280111d92013c89981071fb6000c09d8029222203440b386db02361764235801302a202ca001c017002200148998107222203440b38009036205bc764804f1fb6141c2df84c7000613c478f800700461cdc015800b80da01bc005401d975e005a00dc0051d92004200bc017003d006600291110021002e005804b006a018200bc005002e00442df91050041005e00e84172266) (ReplayFast.packedGroup 2 0x640078001000a002400d8011111a013c7ed85bf0db6001c535800b000628da004c009000a00040078017014217a4003800d0026007c3ab873d00220074015801500150076002800f002e0034009802301c22c7200bc00f002e002400f87530ca6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32975 : (runProg 6 (evenMask 217) (s32975,get4 s32975 0) p32975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h63 h64 h78 h84 h90 h94 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u125 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u118 118) 126) u128 128)
  have u122 := (R (R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126) u128 128)
  have u111 := (R u125 (R u109 Z2320 109) 125)
  have u105 := (R u125 (R u109 Z2323 109) 125)
  have u101 := (R u125 (R u109 Z2325 109) 125)
  have u77 := (R u125 (R u109 Z2327 109) 125)
  have u121 := (R u125 (R u122 (R u113 Z2924 113) 122) 125)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u117 := (R u126 (R u125 (R u109 Z3139 109) 125) 126)
  have u93 := (R u126 (R u125 (R u109 Z3141 109) 125) 126)
  have good : Claims4 f s32975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5035 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1524,(R (R Z5867 u63 63) u127 127),Z1524,Z1524⟩,⟨(R u49 Z2505 49),(R Z7440 u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4220,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1089 u93 93),(R Z5433 u90 90),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1782,(R Z6865 u118 118),Z1782,Z1782⟩,⟨Z2787,(R Z7652 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z363,Z4598,Z363,Z363⟩,⟨Z1182,(R Z5610 u90 90),Z1182,Z1182⟩,⟨(R (R Z2046 u101 101) u111 111),Z7039,(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,(R u64 Z3281 64)⟩,⟨⟨Z565,Z4869,Z565,Z565⟩,⟨(R (R (R Z1305 u90 90) u93 93) u121 121),Z5755,(R (R (R Z1305 u90 90) u93 93) u121 121),(R (R (R Z1305 u90 90) u93 93) u121 121)⟩,⟨(R u43 Z2212 43),(R Z7259 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R Z5222 u90 90),Z936,Z936⟩,⟨Z1589,(R Z6755 u94 94),Z1589,Z1589⟩,⟨(R u113 Z2551 113),(R Z7483 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,Z4390,Z270,Z270⟩,⟨Z1106,Z5500,Z1106,Z1106⟩,⟨Z1856,Z6905,Z1856,Z1856⟩,⟨Z2843,Z7691,Z2843,Z2843⟩⟩,⟨⟨Z387,Z4676,Z387,Z387⟩,⟨Z1198,(R (R (R Z5642 u63 63) u90 90) u127 127),Z1198,Z1198⟩,⟨Z2062,Z7102,Z2062,Z2062⟩,Z3352⟩,⟨⟨Z608,(R (R Z4900 u63 63) u127 127),Z608,Z608⟩,⟨Z1362,(R (R Z5778 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u43 Z2243 43),(R Z7321 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),Z5255,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1630,(R Z6789 u118 118),Z1630,Z1630⟩,⟨(R u113 Z2616 113),(R Z7569 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z305,Z4476,Z305,Z305⟩,⟨(R (R Z1145 u94 94) u118 118),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1887,Z6939,Z1887,Z1887⟩,⟨Z2859,(R Z7738 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z4747,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1224 u20 20),(R (R Z5697 u63 63) u127 127),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2083,(R Z7140 u94 94),Z2083,Z2083⟩,Z3412⟩,⟨⟨Z724,Z4975,Z724,Z724⟩,⟨Z1413,(R (R Z5806 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u107 Z2275 107),(R Z7345 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4046 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1034 84),Z5288,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R Z1677 u94 94) u128 128),Z6833,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u84 Z2669 84),(R Z7608 u118 118),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z340,(R (R (R Z4549 u63 63) u93 93) u127 127),Z340,Z340⟩,⟨Z1161,Z5573,Z1161,Z1161⟩,⟨(R (R (R Z1993 u101 101) u110 110) u118 118),(R Z6973 u94 94),(R (R (R Z1993 u101 101) u110 110) u118 118),(R (R (R Z1993 u101 101) u110 110) u118 118)⟩,⟨Z2999,(R Z7784 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4825 u63 63) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1242,(R Z5725 u93 93),Z1242,Z1242⟩,⟨Z2099,(R Z7206 u94 94),Z2099,Z2099⟩,Z3491⟩,⟨⟨(R u78 Z807 78),(R (R (R Z5011 u63 63) u93 93) u127 127),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u84 Z1447 84),(R (R Z5834 u63 63) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2435,Z7411,Z2435,Z2435⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5041 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1544 u14 14) u62 62),(R Z6715 u16 16),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u113 Z2513 113),Z7450,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,Z4240,Z189,Z189⟩,⟨(R (R Z1094 u93 93) u117 117),Z5449,(R (R Z1094 u93 93) u117 117),(R (R Z1094 u93 93) u117 117)⟩,⟨(R u107 Z1818 107),(R Z6874 u118 118),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2819,(R (R Z7656 u94 94) u118 118),Z2819,Z2819⟩⟩,⟨⟨Z372,Z4612,Z372,Z372⟩,⟨Z1186,(R Z5617 u90 90),Z1186,Z1186⟩,⟨Z2050,(R Z7057 u16 16),Z2050,Z2050⟩,(R u64 (R Z3290 u62 62) 64)⟩,⟨⟨(R Z588 u16 16),Z4876,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1310,Z5761,Z1310,Z1310⟩,⟨(R u43 Z2222 43),(R Z7279 u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z960 u20 20),Z5230,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1606,(R Z6767 u16 16),Z1606,Z1606⟩,⟨(R u113 Z2558 113),(R Z7503 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4408,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1110,(R Z5509 u90 90),Z1110,Z1110⟩,⟨Z1863,(R Z6919 u16 16),Z1863,Z1863⟩,⟨Z2847,(R Z7699 u94 94),Z2847,Z2847⟩⟩,⟨⟨Z393,(R (R Z4692 u63 63) u127 127),Z393,Z393⟩,⟨Z1203,(R (R (R Z5649 u63 63) u90 90) u127 127),Z1203,Z1203⟩,⟨Z2066,Z7110,Z2066,Z2066⟩,Z3372⟩,⟨⟨Z614,Z4927,Z614,Z614⟩,⟨Z1387,(R (R Z5785 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u43 Z2247 43),(R Z7325 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3996,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1022 84),(R (R (R Z5267 u63 63) u93 93) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u64 Z1638 64),(R Z6809 u94 94),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2645,Z7580,Z2645,Z2645⟩⟩,⟨⟨Z320,Z4500,Z320,Z320⟩,⟨Z1149,Z5553,Z1149,Z1149⟩,⟨Z1943,(R Z6950 u94 94),Z1943,Z1943⟩,⟨Z2876,(R Z7759 u118 118),Z2876,Z2876⟩⟩,⟨⟨Z462,Z4780,Z462,Z462⟩,⟨(R u84 Z1228 84),(R (R Z5706 u63 63) u127 127),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2087,(R Z7163 u118 118),Z2087,Z2087⟩,Z3434⟩,⟨⟨(R Z749 u16 16),(R Z4981 u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1419,(R (R Z5813 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u45 Z2297 45),(R (R Z7358 u16 16) u118 118),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1038 84),Z5299,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1731,(R Z6848 u94 94),Z1731,Z1731⟩,⟨(R u84 Z2673 84),Z7618,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z346,Z4556,Z346,Z346⟩,⟨Z1165,Z5581,Z1165,Z1165⟩,⟨Z2000,Z6993,Z2000,Z2000⟩,⟨(R u107 Z3045 107),Z7797,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4835 u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u84 Z1246 84),(R Z5738 u93 93),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2155,Z7227,Z2155,Z2155⟩,Z3498⟩,⟨⟨Z813,Z5016,Z813,Z813⟩,⟨(R u84 Z1457 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),Z7415,(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z905 u20 20),(R (R Z5046 u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1574,Z6724,Z1574,Z1574⟩,⟨Z2522,(R Z7456 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z206 1),Z4337,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1098,(R (R Z5472 u63 63) u127 127),Z1098,Z1098⟩,⟨Z1833,Z6890,Z1833,Z1833⟩,⟨(R (R Z2834 u117 117) u127 127),Z7662,(R (R Z2834 u117 117) u127 127),(R (R Z2834 u117 117) u127 127)⟩⟩,⟨⟨(R Z378 u16 16),Z4628,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1190,(R (R (R Z5624 u63 63) u90 90) u127 127),Z1190,Z1190⟩,⟨Z2054,Z7069,Z2054,Z2054⟩,Z3320⟩,⟨⟨Z592,Z4885,Z592,Z592⟩,⟨Z1318,(R (R Z5767 u63 63) u127 127),Z1318,Z1318⟩,⟨(R u107 Z2228 107),(R Z7299 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z970 84),(R Z5235 u90 90),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z6772 u16 16),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u49 Z2588 49),(R Z7532 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4436 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1114,(R Z5517 u90 90),Z1114,Z1114⟩,⟨Z1875,(R Z6925 u16 16),Z1875,Z1875⟩,⟨(R u64 Z2851 64),Z7706,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z397,Z4710,Z397,Z397⟩,⟨Z1210,(R Z5660 u93 93),Z1210,Z1210⟩,⟨Z2072,Z7121,Z2072,Z2072⟩,Z3380⟩,⟨⟨(R u45 Z634 45),Z4934,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1392,Z5792,Z1392,Z1392⟩,⟨(R u43 Z2251 43),(R Z7333 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4006 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1026 84),Z5272,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1656,Z6813,Z1656,Z1656⟩,⟨(R Z2653 u20 20),(R Z7593 u118 118),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z328,(R Z4520 u93 93),Z328,Z328⟩,⟨Z1153,Z5559,Z1153,Z1153⟩,⟨Z1962,Z6961,Z1962,Z1962⟩,⟨(R Z2889 u118 118),(R (R Z7772 u94 94) u118 118),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨Z475,Z4810,Z475,Z475⟩,⟨(R u84 Z1233 84),(R Z5712 u93 93),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2091,(R (R Z7184 u16 16) u118 118),Z2091,Z2091⟩,Z3460⟩,⟨⟨Z767,(R Z4988 u90 90),Z767,Z767⟩,⟨Z1426,Z5820,Z1426,Z1426⟩,⟨(R u45 Z2310 45),(R (R Z7365 u16 16) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3679⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4120 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1042,(R (R Z5306 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1756,(R (R Z6852 u94 94) u118 118),Z1756,Z1756⟩,⟨(R u49 Z2688 49),Z7633,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z350,Z4572,Z350,Z350⟩,⟨Z1172,(R Z5588 u90 90),Z1172,Z1172⟩,⟨Z2020,(R Z7003 u94 94),Z2020,Z2020⟩,⟨(R u64 Z3070 64),Z7809,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4858 u63 63) u93 93) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1258,(R Z5743 u93 93),Z1258,Z1258⟩,⟨(R Z2178 u58 58),Z7238,(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3505⟩,⟨⟨(R u78 Z817 78),Z5023,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1467,Z5853,Z1467,Z1467⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z7419 u118 118),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z921 84),Z5051,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1580,(R Z6739 u94 94),Z1580,Z1580⟩,⟨(R u49 Z2528 49),(R Z7464 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,(R (R Z4366 u63 63) u127 127),Z247,Z247⟩,⟨Z1102,(R (R Z5493 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1847,(R Z6897 u118 118),Z1847,Z1847⟩,⟨(R (R Z2839 u117 117) u127 127),(R Z7678 u118 118),(R (R Z2839 u117 117) u127 127),(R (R Z2839 u117 117) u127 127)⟩⟩,⟨⟨Z382,(R (R Z4646 u63 63) u127 127),Z382,Z382⟩,⟨Z1194,(R (R (R Z5631 u63 63) u90 90) u127 127),Z1194,Z1194⟩,⟨Z2058,(R Z7086 u94 94),Z2058,Z2058⟩,Z3335⟩,⟨⟨Z602,(R (R Z4893 u63 63) u127 127),Z602,Z602⟩,⟨(R Z1330 u58 58),Z5771,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u107 Z2239 107),(R Z7309 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R Z5247 u93 93),Z980,Z980⟩,⟨Z1625,Z6781,Z1625,Z1625⟩,⟨(R u113 Z2605 113),(R Z7536 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4456 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1127,(R (R Z5531 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1882,Z6934,Z1882,Z1882⟩,⟨(R u64 Z2855 64),(R Z7734 u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z405,(R (R Z4726 u63 63) u127 127),Z405,Z405⟩,⟨Z1217,(R (R Z5679 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2079,(R Z7133 u118 118),Z2079,Z2079⟩,Z3393⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R Z4965 u63 63) u127 127),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1408,(R (R Z5801 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u107 Z2271 107),(R Z7338 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1030 84),Z5279,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1672 u94 94),Z6821,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2662,(R Z7600 u94 94),Z2662,Z2662⟩⟩,⟨⟨Z333,(R Z4536 u93 93),Z333,Z333⟩,⟨Z1157,(R (R Z5565 u63 63) u127 127),Z1157,Z1157⟩,⟨Z1969,Z6966,Z1969,Z1969⟩,⟨(R u126 (R u122 Z2983 122) 126),(R (R Z7778 u94 94) u118 118),(R u126 (R u122 Z2983 122) 126),(R u126 (R u122 Z2983 122) 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4817,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1237,(R Z5719 u93 93),Z1237,Z1237⟩,⟨Z2095,(R Z7193 u94 94),Z2095,Z2095⟩,Z3465⟩,⟨⟨(R (R Z776 u77 77) u111 111),Z4998,(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R Z1435 u20 20),Z5828,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2334 45),(R (R Z7379 u16 16) u118 118),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3684⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4208,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1065,(R Z5418 u90 90),Z1065,Z1065⟩,⟨Z1778,Z6858,Z1778,Z1778⟩,⟨(R Z2756 u62 62),Z7644,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z356,(R (R Z4586 u63 63) u127 127),Z356,Z356⟩,⟨Z1178,(R (R Z5603 u90 90) u93 93),Z1178,Z1178⟩,⟨Z2032,(R Z7012 u118 118),Z2032,Z2032⟩,⟨(R u122 Z3092 122),(R Z7833 u118 118),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R u107 Z556 107),Z4863,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1280,(R (R (R Z5749 u63 63) u93 93) u127 127),Z1280,Z1280⟩,⟨(R u122 Z2201 122),(R Z7248 u94 94),(R u122 Z2201 122),(R u122 Z2201 122)⟩,Z3521⟩,⟨⟨Z823,Z5030,Z823,Z823⟩,⟨(R Z1489 u61 61),(R (R Z5859 u63 63) u127 127),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u49 Z2496 49),Z7434,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5037,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1530,(R (R Z5870 u63 63) u127 127),Z1530,Z1530⟩,⟨(R u113 Z2506 113),Z7441,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z185,Z4224,Z185,Z185⟩,⟨(R (R Z1090 u93 93) u117 117),(R Z5435 u90 90),(R (R Z1090 u93 93) u117 117),(R (R Z1090 u93 93) u117 117)⟩,⟨Z1784,Z6869,Z1784,Z1784⟩,⟨Z2797,(R Z7653 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z365,Z4600,Z365,Z365⟩,⟨Z1183,(R Z5613 u90 90),Z1183,Z1183⟩,⟨(R Z2047 u111 111),Z7040,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u64 Z3282 64)⟩,⟨⟨Z579,Z4871,Z579,Z579⟩,⟨(R (R Z1306 u93 93) u121 121),Z5756,(R (R Z1306 u93 93) u121 121),(R (R Z1306 u93 93) u121 121)⟩,⟨(R u43 Z2213 43),(R Z7260 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z957 u20 20),Z5223,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1594 u63 63),Z6758,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u113 Z2552 113),(R Z7492 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4394,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1107,(R (R Z5502 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1858,Z6909,Z1858,Z1858⟩,⟨Z2844,Z7694,Z2844,Z2844⟩⟩,⟨⟨Z390,Z4680,Z390,Z390⟩,⟨Z1199,(R Z5643 u90 90),Z1199,Z1199⟩,⟨Z2063,(R Z7103 u118 118),Z2063,Z2063⟩,Z3353⟩,⟨⟨Z610,(R (R Z4902 u63 63) u127 127),Z610,Z610⟩,⟨Z1365,Z5779,Z1365,Z1365⟩,⟨(R u43 Z2244 43),(R Z7322 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3888,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1019 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u64 Z1632 64),(R Z6797 u94 94),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2617 113),Z7572,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z4480,Z308,Z308⟩,⟨(R (R Z1146 u94 94) u118 118),Z5544,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1888,Z6940,Z1888,Z1888⟩,⟨(R u64 Z2860 64),Z7742,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4750 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1225,Z5699,Z1225,Z1225⟩,⟨Z2084,(R (R Z7141 u94 94) u118 118),Z2084,Z2084⟩,Z3417⟩,⟨⟨(R Z746 u16 16),Z4976,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1414,Z5807,Z1414,Z1414⟩,⟨(R u107 Z2276 107),(R (R Z7349 u16 16) u118 118),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4047 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1035 84),(R (R Z5291 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6834,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u84 Z2670 84),Z7612,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z341,(R (R (R Z4550 u63 63) u93 93) u127 127),Z341,Z341⟩,⟨Z1162,(R (R Z5576 u63 63) u127 127),Z1162,Z1162⟩,⟨(R (R (R Z1994 u101 101) u110 110) u118 118),Z6976,(R (R (R Z1994 u101 101) u110 110) u118 118),(R (R (R Z1994 u101 101) u110 110) u118 118)⟩,⟨(R u43 Z3009 43),(R (R Z7787 u94 94) u118 118),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4827 u90 90) u93 93),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1243,(R Z5728 u93 93),Z1243,Z1243⟩,⟨Z2100,Z7215,Z2100,Z2100⟩,Z3493⟩,⟨⟨Z810,Z5013,Z810,Z810⟩,⟨(R u84 Z1448 84),(R (R Z5836 u63 63) u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u64 Z2449 64),Z7412,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3774,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1545 u14 14) u62 62),Z6718,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u113 Z2514 113),(R Z7453 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z4244,Z194,Z194⟩,⟨Z1095,(R (R Z5453 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u107 Z1819 107),Z6886,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2820,(R Z7657 u94 94),Z2820,Z2820⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4618 u63 63) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1187,(R Z5620 u90 90),Z1187,Z1187⟩,⟨Z2051,(R (R Z7059 u16 16) u94 94),Z2051,Z2051⟩,Z3317⟩,⟨⟨Z589,Z4879,Z589,Z589⟩,⟨Z1312,Z5763,Z1312,Z1312⟩,⟨(R u43 Z2223 43),(R Z7294 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z962,Z5231,Z962,Z962⟩,⟨Z1615,(R Z6768 u16 16),Z1615,Z1615⟩,⟨Z2575,Z7506,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4418 u63 63) u127 127),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1111,(R Z5511 u90 90),Z1111,Z1111⟩,⟨Z1864,(R Z6920 u16 16),Z1864,Z1864⟩,⟨(R u64 Z2848 64),(R Z7700 u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z394,Z4696,Z394,Z394⟩,⟨Z1204,(R (R (R Z5651 u63 63) u90 90) u127 127),Z1204,Z1204⟩,⟨Z2067,Z7112,Z2067,Z2067⟩,Z3373⟩,⟨⟨Z615,Z4930,Z615,Z615⟩,⟨Z1388,(R (R Z5787 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u43 Z2248 43),(R Z7327 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3997 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1023 84),Z5269,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u64 Z1640 64),Z6810,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2650 u20 20),(R Z7584 u118 118),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z321,(R (R Z4510 u63 63) u127 127),Z321,Z321⟩,⟨Z1150,Z5554,Z1150,Z1150⟩,⟨Z1955,Z6956,Z1955,Z1955⟩,⟨Z2885,(R Z7769 u94 94),Z2885,Z2885⟩⟩,⟨⟨Z463,(R (R Z4783 u63 63) u127 127),Z463,Z463⟩,⟨Z1229,(R Z5709 u93 93),Z1229,Z1229⟩,⟨Z2088,(R Z7175 u16 16),Z2088,Z2088⟩,Z3436⟩,⟨⟨Z750,(R Z4983 u90 90),Z750,Z750⟩,⟨Z1420,(R (R Z5815 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u45 Z2299 45),(R (R Z7362 u16 16) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3671⟩⟩,⟨⟨⟨Z139,Z4108,Z139,Z139⟩,⟨(R u84 Z1039 84),(R (R Z5302 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1742,(R Z6849 u94 94),Z1742,Z1742⟩,⟨(R u84 Z2674 84),(R Z7619 u118 118),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z347,Z4560,Z347,Z347⟩,⟨Z1166,(R (R Z5583 u63 63) u127 127),Z1166,Z1166⟩,⟨Z2006,(R Z6997 u118 118),Z2006,Z2006⟩,⟨(R (R Z3047 u121 121) u127 127),Z7798,(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4837 u63 63) u90 90) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1247,(R Z5739 u93 93),Z1247,Z1247⟩,⟨Z2173,Z7228,Z2173,Z2173⟩,Z3500⟩,⟨⟨(R u78 Z814 78),Z5017,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1458,Z5847,Z1458,Z1458⟩,⟨(R (R Z2483 u110 110) u111 111),Z7416,(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z906 u20 20),Z5047,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1575,Z6725,Z1575,Z1575⟩,⟨(R u49 Z2523 49),(R (R Z7457 u94 94) u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4338,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1099,(R (R Z5480 u63 63) u127 127),Z1099,Z1099⟩,⟨Z1837,Z6891,Z1837,Z1837⟩,⟨(R (R Z2835 u117 117) u127 127),Z7673,(R (R Z2835 u117 117) u127 127),(R (R Z2835 u117 117) u127 127)⟩⟩,⟨⟨(R Z379 u16 16),Z4632,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1191,(R Z5627 u90 90),Z1191,Z1191⟩,⟨Z2055,(R Z7073 u94 94),Z2055,Z2055⟩,Z3321⟩,⟨⟨Z593,Z4886,Z593,Z593⟩,⟨Z1319,Z5768,Z1319,Z1319⟩,⟨(R u107 Z2229 107),(R (R Z7303 u16 16) u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z971 84),(R (R Z5236 u90 90) u93 93),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1622 u93 93) u127 127),(R Z6773 u16 16),(R (R Z1622 u93 93) u127 127),(R (R Z1622 u93 93) u127 127)⟩,⟨(R u113 Z2602 113),(R Z7533 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4450 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1115,(R (R (R Z5520 u63 63) u90 90) u127 127),Z1115,Z1115⟩,⟨Z1876,(R Z6927 u16 16),Z1876,Z1876⟩,⟨Z2852,Z7707,Z2852,Z2852⟩⟩,⟨⟨Z399,Z4712,Z399,Z399⟩,⟨Z1211,(R (R (R Z5662 u63 63) u93 93) u127 127),Z1211,Z1211⟩,⟨Z2076,(R Z7124 u118 118),Z2076,Z2076⟩,Z3382⟩,⟨⟨(R u78 Z708 78),(R (R Z4936 u63 63) u127 127),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1393,(R (R Z5795 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u43 Z2252 43),(R (R Z7334 u16 16) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4008 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1027 84),Z5273,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1657,(R Z6814 u118 118),Z1657,Z1657⟩,⟨(R Z2654 u20 20),(R Z7597 u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z329,(R Z4526 u93 93),Z329,Z329⟩,⟨Z1154,Z5561,Z1154,Z1154⟩,⟨Z1964,(R Z6962 u94 94),Z1964,Z1964⟩,⟨(R (R Z2890 u118 118) u128 128),(R Z7773 u94 94),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4812 u63 63) u127 127),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u84 Z1234 84),(R Z5713 u93 93),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2092,Z7189,Z2092,Z2092⟩,Z3462⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R (R (R Z4990 u63 63) u90 90) u127 127),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨Z1429,(R (R Z5822 u63 63) u127 127),Z1429,Z1429⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7366 u16 16) u94 94) u118 118),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3680⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4202 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1044,Z5307,Z1044,Z1044⟩,⟨Z1768,(R Z6853 u94 94),Z1768,Z1768⟩,⟨(R u49 Z2694 49),(R Z7634 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z351,Z4574,Z351,Z351⟩,⟨Z1175,(R Z5589 u90 90),Z1175,Z1175⟩,⟨Z2021,(R Z7004 u94 94),Z2021,Z2021⟩,⟨(R Z3076 u58 58),(R Z7812 u118 118),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u107 Z548 107),Z4859,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1275,(R Z5744 u93 93),Z1275,Z1275⟩,⟨(R Z2179 u58 58),(R Z7239 u94 94),(R Z2179 u58 58),(R Z2179 u58 58)⟩,Z3506⟩,⟨⟨(R u78 Z818 78),Z5024,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1468,Z5854,Z1468,Z1468⟩,⟨(R u49 Z2490 49),(R Z7425 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z922 84),(R (R Z5053 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1583,Z6740,Z1583,Z1583⟩,⟨(R u49 Z2529 49),(R Z7470 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,(R (R Z4368 u63 63) u127 127),Z263,Z263⟩,⟨Z1103,Z5494,Z1103,Z1103⟩,⟨Z1849,Z6898,Z1849,Z1849⟩,⟨Z2840,Z7679,Z2840,Z2840⟩⟩,⟨⟨Z383,(R (R Z4648 u63 63) u127 127),Z383,Z383⟩,⟨Z1195,(R Z5635 u90 90),Z1195,Z1195⟩,⟨Z2059,Z7097,Z2059,Z2059⟩,Z3337⟩,⟨⟨Z603,Z4894,Z603,Z603⟩,⟨(R Z1331 u58 58),(R (R Z5773 u63 63) u127 127),(R Z1331 u58 58),(R Z1331 u58 58)⟩,⟨(R u107 Z2240 107),(R (R Z7311 u16 16) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,Z5248,Z988,Z988⟩,⟨Z1626,(R Z6784 u94 94),Z1626,Z1626⟩,⟨(R u113 Z2612 113),(R Z7553 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z296,(R (R (R Z4466 u63 63) u90 90) u127 127),Z296,Z296⟩,⟨Z1133,(R Z5532 u93 93),Z1133,Z1133⟩,⟨Z1884,Z6936,Z1884,Z1884⟩,⟨Z2856,(R Z7735 u94 94),Z2856,Z2856⟩⟩,⟨⟨Z406,(R (R Z4728 u63 63) u127 127),Z406,Z406⟩,⟨Z1221,(R (R Z5686 u63 63) u127 127),Z1221,Z1221⟩,⟨Z2080,(R Z7137 u94 94),Z2080,Z2080⟩,Z3394⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R Z4966 u90 90),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1409,Z5802,Z1409,Z1409⟩,⟨(R u107 Z2272 107),(R (R Z7339 u16 16) u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4032,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1031 84),Z5281,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1673 u94 94) u128 128),Z6823,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u84 Z2663 84),(R (R Z7601 u94 94) u118 118),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z334,(R Z4538 u93 93),Z334,Z334⟩,⟨Z1158,Z5568,Z1158,Z1158⟩,⟨Z1982,(R Z6967 u118 118),Z1982,Z1982⟩,⟨(R u126 (R u122 Z2984 122) 126),(R Z7779 u94 94),(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩⟩,⟨⟨(R u78 Z492 78),Z4818,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u84 Z1238 84),(R Z5720 u93 93),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2096,Z7194,Z2096,Z2096⟩,Z3467⟩,⟨⟨(R u78 Z804 78),Z4999,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u84 Z1444 84),Z5829,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7388 u16 16) u118 118),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3686⟩⟩,⟨⟨⟨Z172,(R Z4212 u93 93),Z172,Z172⟩,⟨Z1067,Z5423,Z1067,Z1067⟩,⟨Z1779,Z6860,Z1779,Z1779⟩,⟨Z2757,Z7646,Z2757,Z2757⟩⟩,⟨⟨Z357,(R (R Z4588 u63 63) u127 127),Z357,Z357⟩,⟨Z1179,(R (R Z5604 u90 90) u93 93),Z1179,Z1179⟩,⟨Z2041,(R Z7023 u118 118),Z2041,Z2041⟩,⟨(R u122 Z3093 122),Z7834,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R u107 Z557 107),Z4864,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R (R Z5751 u63 63) u93 93) u127 127),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R (R Z2203 u105 105) u110 110),Z7251,(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩,Z3524⟩,⟨⟨Z828,Z5031,Z828,Z828⟩,⟨(R Z1492 u61 61),(R (R Z5861 u63 63) u127 127),(R Z1492 u61 61),(R Z1492 u61 61)⟩,⟨(R u49 Z2497 49),(R Z7435 u94 94),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5038,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1540 u14 14),Z6449,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u113 Z2509 113),(R Z7444 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4232,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1091 u117 117),(R Z5439 u90 90),(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨(R u43 Z1789 43),(R Z6870 u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2809 u63 63),(R Z7654 u94 94),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z366,Z4604,Z366,Z366⟩,⟨Z1184,(R Z5614 u90 90),Z1184,Z1184⟩,⟨(R (R Z2048 u101 101) u111 111),Z7041,(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z586 u16 16),Z4872,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1308,Z5757,Z1308,Z1308⟩,⟨(R u43 Z2214 43),(R (R Z7261 u94 94) u118 118),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z958 u20 20),(R Z5224 u93 93),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1603,(R Z6764 u16 16),Z1603,Z1603⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7493,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨(R Z272 u14 14),Z4398,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1108,(R (R Z5505 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1859,(R Z6917 u16 16),Z1859,Z1859⟩,⟨(R u64 Z2845 64),(R Z7697 u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z391,Z4684,Z391,Z391⟩,⟨Z1200,(R (R (R Z5646 u63 63) u90 90) u127 127),Z1200,Z1200⟩,⟨Z2064,Z7108,Z2064,Z2064⟩,Z3357⟩,⟨⟨Z612,Z4923,Z612,Z612⟩,⟨Z1371,(R (R Z5782 u63 63) u127 127),Z1371,Z1371⟩,⟨(R u43 Z2245 43),(R (R Z7323 u16 16) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3890,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1020 84),(R Z5258 u93 93),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u64 Z1634 64),Z6800,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2626,(R Z7574 u118 118),Z2626,Z2626⟩⟩,⟨⟨Z309,Z4496,Z309,Z309⟩,⟨(R (R Z1147 u94 94) u118 118),Z5547,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1889,Z6941,Z1889,Z1889⟩,⟨Z2872,Z7754,Z2872,Z2872⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),Z4774,(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R Z1226 u20 20),(R (R Z5701 u63 63) u127 127),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2085,(R Z7142 u94 94),Z2085,Z2085⟩,Z3432⟩,⟨⟨(R Z747 u16 16),(R (R Z4978 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1416,Z5808,Z1416,Z1416⟩,⟨(R u107 Z2277 107),(R (R Z7353 u16 16) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4048 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1036 84),(R (R Z5297 u63 63) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6839 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2671,Z7613,Z2671,Z2671⟩⟩,⟨⟨Z343,(R (R (R Z4551 u63 63) u93 93) u127 127),Z343,Z343⟩,⟨Z1163,Z5577,Z1163,Z1163⟩,⟨(R (R Z1995 u110 110) u118 118),(R Z6978 u118 118),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨(R u107 Z3033 107),(R Z7788 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z512,(R Z4833 u90 90),Z512,Z512⟩,⟨(R u84 Z1244 84),(R (R (R Z5731 u63 63) u93 93) u127 127),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2101,(R Z7218 u94 94),Z2101,Z2101⟩,Z3495⟩,⟨⟨Z811,Z5014,Z811,Z811⟩,⟨Z1449,Z5840,Z1449,Z1449⟩,⟨(R Z2457 u16 16),Z7413,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z5043,Z883,Z883⟩,⟨Z1572,Z6719,Z1572,Z1572⟩,⟨(R u113 Z2520 113),(R Z7454 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4250 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R Z5459 u93 93),Z1096,Z1096⟩,⟨(R u107 Z1827 107),Z6887,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2823,Z7660,Z2823,Z2823⟩⟩,⟨⟨Z376,(R (R Z4620 u63 63) u127 127),Z376,Z376⟩,⟨Z1188,(R Z5621 u90 90),Z1188,Z1188⟩,⟨Z2052,(R Z7062 u16 16),Z2052,Z2052⟩,Z3318⟩,⟨⟨(R Z590 u16 16),Z4880,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1313,Z5764,Z1313,Z1313⟩,⟨(R u43 Z2224 43),(R Z7295 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3553⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R u84 Z967 84),Z5232,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1619 u93 93),(R Z6769 u16 16),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2576 49),(R Z7522 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4420 u63 63) u127 127),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1112,(R Z5512 u90 90),Z1112,Z1112⟩,⟨Z1867,(R Z6922 u16 16),Z1867,Z1867⟩,⟨(R u64 Z2849 64),(R (R Z7701 u94 94) u118 118),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z395,Z4700,Z395,Z395⟩,⟨Z1205,(R Z5653 u93 93),Z1205,Z1205⟩,⟨Z2068,Z7118,Z2068,Z2068⟩,Z3375⟩,⟨⟨Z616,Z4932,Z616,Z616⟩,⟨Z1389,Z5789,Z1389,Z1389⟩,⟨(R u43 Z2249 43),(R (R Z7328 u16 16) u118 118),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4000 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1024 84),Z5270,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u64 Z1643 64),Z6811,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2651 u20 20),(R Z7588 u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z323,(R (R Z4512 u63 63) u127 127),Z323,Z323⟩,⟨Z1151,Z5555,Z1151,Z1151⟩,⟨Z1956,Z6959,Z1956,Z1956⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z7770 u94 94),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z469,(R Z4800 u90 90),Z469,Z469⟩,⟨Z1231,(R Z5710 u93 93),Z1231,Z1231⟩,⟨Z2089,(R Z7176 u16 16),Z2089,Z2089⟩,Z3437⟩,⟨⟨Z756,(R Z4985 u90 90),Z756,Z756⟩,⟨Z1423,Z5818,Z1423,Z1423⟩,⟨(R u45 Z2301 45),(R (R Z7363 u16 16) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3672⟩⟩,⟨⟨⟨Z141,Z4112,Z141,Z141⟩,⟨(R u84 Z1040 84),Z5303,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1754,(R Z6850 u94 94),Z1754,Z1754⟩,⟨Z2675,(R Z7623 u118 118),Z2675,Z2675⟩⟩,⟨⟨Z348,Z4568,Z348,Z348⟩,⟨Z1167,(R (R Z5585 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2017,(R Z7001 u94 94),Z2017,Z2017⟩,⟨Z3052,Z7803,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4848 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1251,(R Z5740 u93 93),Z1251,Z1251⟩,⟨(R Z2176 u58 58),(R Z7229 u94 94),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3501⟩,⟨⟨(R u78 Z815 78),Z5018,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u84 Z1459 84),(R (R Z5849 u63 63) u127 127),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),Z7417,(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z907 u20 20),Z5048,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1577,Z6735,Z1577,Z1577⟩,⟨(R u49 Z2525 49),(R Z7458 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4354,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1100,Z5484,Z1100,Z1100⟩,⟨Z1840,(R Z6892 u94 94),Z1840,Z1840⟩,⟨(R Z2836 u117 117),(R Z7674 u118 118),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z380,Z4636,Z380,Z380⟩,⟨Z1192,(R Z5628 u90 90),Z1192,Z1192⟩,⟨Z2056,(R Z7078 u118 118),Z2056,Z2056⟩,Z3322⟩,⟨⟨Z594,(R (R Z4888 u63 63) u127 127),Z594,Z594⟩,⟨Z1321,Z5769,Z1321,Z1321⟩,⟨(R u107 Z2230 107),(R Z7307 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z972 84),(R Z5244 u90 90),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1623 u127 127),(R (R Z6775 u16 16) u118 118),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u113 Z2603 113),(R Z7534 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4452 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1122,(R Z5521 u93 93),Z1122,Z1122⟩,⟨Z1878,(R (R Z6928 u16 16) u118 118),Z1878,Z1878⟩,⟨Z2853,(R Z7708 u118 118),Z2853,Z2853⟩⟩,⟨⟨Z400,(R (R Z4718 u63 63) u127 127),Z400,Z400⟩,⟨Z1215,Z5669,Z1215,Z1215⟩,⟨Z2077,(R Z7128 u94 94),Z2077,Z2077⟩,Z3388⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u94 94),Z4960,(R (R u78 (R Z718 u77 77) 78) u94 94),(R (R u78 (R Z718 u77 77) 78) u94 94)⟩,⟨Z1397,Z5797,Z1397,Z1397⟩,⟨(R u107 Z2269 107),(R Z7335 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z4012,Z88,Z88⟩,⟨(R u84 Z1028 84),Z5274,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1659,Z6815,Z1659,Z1659⟩,⟨Z2659,(R Z7598 u94 94),Z2659,Z2659⟩⟩,⟨⟨Z330,(R Z4532 u93 93),Z330,Z330⟩,⟨Z1155,Z5562,Z1155,Z1155⟩,⟨Z1965,Z6963,Z1965,Z1965⟩,⟨(R Z2891 u128 128),(R Z7776 u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4813 u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1235,(R Z5714 u93 93),Z1235,Z1235⟩,⟨Z2093,Z7191,Z2093,Z2093⟩,Z3463⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z4992,(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨Z1432,Z5823,Z1432,Z1432⟩,⟨(R u45 Z2330 45),(R (R Z7367 u16 16) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3682⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4204 u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1063,(R (R Z5309 u63 63) u127 127),Z1063,Z1063⟩,⟨Z1769,Z6856,Z1769,Z1769⟩,⟨Z2750,Z7635,Z2750,Z2750⟩⟩,⟨⟨Z353,Z4576,Z353,Z353⟩,⟨Z1176,(R Z5595 u90 90),Z1176,Z1176⟩,⟨Z2028,(R (R Z7005 u94 94) u118 118),Z2028,Z2028⟩,⟨(R u122 Z3080 122),(R Z7819 u118 118),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R u107 Z551 107),Z4860,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1278,(R (R (R Z5746 u63 63) u93 93) u127 127),Z1278,Z1278⟩,⟨(R u122 Z2195 122),Z7240,(R u122 Z2195 122),(R u122 Z2195 122)⟩,Z3517⟩,⟨⟨(R u78 Z819 78),(R (R Z5028 u63 63) u127 127),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1471,(R (R Z5856 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u49 Z2491 49),Z7428,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z925 84),(R (R Z5055 u63 63) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1584,Z6742,Z1584,Z1584⟩,⟨(R u49 Z2532 49),(R Z7475 u118 118),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z268 u14 14),Z4384,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1104,(R (R Z5498 u63 63) u127 127),Z1104,Z1104⟩,⟨Z1850,(R Z6901 u16 16),Z1850,Z1850⟩,⟨Z2841,(R Z7682 u118 118),Z2841,Z2841⟩⟩,⟨⟨Z384,(R (R Z4670 u63 63) u127 127),Z384,Z384⟩,⟨Z1196,(R (R (R Z5637 u63 63) u90 90) u127 127),Z1196,Z1196⟩,⟨Z2060,(R Z7098 u94 94),Z2060,Z2060⟩,Z3339⟩,⟨⟨Z605,(R (R Z4897 u63 63) u127 127),Z605,Z605⟩,⟨Z1360,Z5774,Z1360,Z1360⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z7316 u16 16) u118 118),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),Z5253,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1627,Z6786,Z1627,Z1627⟩,⟨(R u113 Z2613 113),Z7567,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,(R (R (R Z4468 u63 63) u90 90) u127 127),Z300,Z300⟩,⟨(R Z1142 u94 94),(R Z5537 u93 93),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1885,(R Z6937 u94 94),Z1885,Z1885⟩,⟨(R u64 Z2857 64),(R Z7736 u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4743,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1222 u20 20),(R (R Z5692 u63 63) u127 127),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2081,(R Z7138 u94 94),Z2081,Z2081⟩,Z3395⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4967,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1410,Z5803,Z1410,Z1410⟩,⟨(R u107 Z2273 107),(R Z7343 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1032 84),(R (R Z5284 u63 63) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z6825 u118 118),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u84 Z2664 84),(R Z7602 u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z335,(R Z4539 u93 93),Z335,Z335⟩,⟨Z1159,Z5569,Z1159,Z1159⟩,⟨(R (R (R Z1990 u101 101) u110 110) u118 118),Z6971,(R (R (R Z1990 u101 101) u110 110) u118 118),(R (R (R Z1990 u101 101) u110 110) u118 118)⟩,⟨(R u126 (R u122 Z2989 122) 126),(R Z7782 u94 94),(R u126 (R u122 Z2989 122) 126),(R u126 (R u122 Z2989 122) 126)⟩⟩,⟨⟨(R u78 Z496 78),Z4822,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u84 Z1239 84),(R Z5721 u93 93),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2097,Z7196,Z2097,Z2097⟩,Z3488⟩,⟨⟨(R u78 Z805 78),(R (R Z5001 u63 63) u127 127),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1445,(R (R Z5831 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7398,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3688⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4214,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1068,(R (R Z5430 u63 63) u127 127),Z1068,Z1068⟩,⟨Z1780,Z6863,Z1780,Z1780⟩,⟨(R Z2758 u62 62),Z7647,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z359,Z4592,Z359,Z359⟩,⟨Z1180,(R (R Z5605 u90 90) u93 93),Z1180,Z1180⟩,⟨(R (R Z2043 u101 101) u111 111),(R Z7027 u118 118),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R u122 Z3094 122),(R Z7837 u118 118),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4867 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1302 u90 90) u93 93) u121 121),Z5753,(R (R (R Z1302 u90 90) u93 93) u121 121),(R (R (R Z1302 u90 90) u93 93) u121 121)⟩,⟨(R u43 Z2210 43),(R Z7257 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5032,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1520,Z5863,Z1520,Z1520⟩,⟨(R u49 Z2499 49),Z7436,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5039,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1541 u62 62),Z6713,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u113 Z2510 113),(R Z7449 u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4236,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1093 u93 93) u117 117),(R (R (R Z5442 u63 63) u90 90) u127 127),(R (R Z1093 u93 93) u117 117),(R (R Z1093 u93 93) u117 117)⟩,⟨(R u107 Z1815 107),Z6871,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2810,(R Z7655 u94 94),Z2810,Z2810⟩⟩,⟨⟨Z369,Z4608,Z369,Z369⟩,⟨Z1185,(R (R (R Z5616 u63 63) u90 90) u127 127),Z1185,Z1185⟩,⟨Z2049,(R Z7044 u94 94),Z2049,Z2049⟩,(R u64 Z3284 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z4875 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1309,(R (R Z5760 u63 63) u127 127),Z1309,Z1309⟩,⟨(R u43 Z2216 43),(R Z7262 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z959 u20 20),Z5225,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1604,(R Z6766 u16 16),Z1604,Z1604⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7502,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨(R Z273 u14 14),Z4406,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1109,(R (R Z5507 u63 63) u127 127),Z1109,Z1109⟩,⟨Z1862,(R Z6918 u16 16),Z1862,Z1862⟩,⟨Z2846,(R Z7698 u94 94),Z2846,Z2846⟩⟩,⟨⟨Z392,(R (R Z4690 u63 63) u127 127),Z392,Z392⟩,⟨Z1201,(R Z5647 u90 90),Z1201,Z1201⟩,⟨Z2065,(R Z7109 u94 94),Z2065,Z2065⟩,Z3359⟩,⟨⟨Z613,(R Z4924 u90 90),Z613,Z613⟩,⟨Z1383,Z5783,Z1383,Z1383⟩,⟨(R u43 Z2246 43),(R Z7324 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1021 84),(R Z5263 u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1636,Z6806,Z1636,Z1636⟩,⟨Z2628,(R Z7579 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z310,Z4498,Z310,Z310⟩,⟨Z1148,(R (R Z5550 u63 63) u127 127),Z1148,Z1148⟩,⟨(R u45 Z1892 45),(R Z6942 u118 118),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2873,(R Z7755 u118 118),Z2873,Z2873⟩⟩,⟨⟨Z459,Z4779,Z459,Z459⟩,⟨(R Z1227 u20 20),(R (R Z5704 u63 63) u127 127),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2086,Z7145,Z2086,Z2086⟩,Z3433⟩,⟨⟨(R Z748 u16 16),(R Z4979 u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1417,(R (R Z5810 u63 63) u127 127),Z1417,Z1417⟩,⟨(R u107 Z2278 107),(R Z7354 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1037 84),Z5298,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6842,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u84 Z2672 84),(R Z7614 u118 118),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z344,(R (R (R Z4552 u63 63) u93 93) u127 127),Z344,Z344⟩,⟨Z1164,(R (R Z5580 u63 63) u127 127),Z1164,Z1164⟩,⟨Z1996,(R Z6992 u94 94),Z1996,Z1996⟩,⟨(R u107 Z3035 107),(R (R Z7791 u94 94) u118 118),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4834 u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u84 Z1245 84),(R (R (R Z5737 u63 63) u93 93) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7219,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3496⟩,⟨⟨Z812,Z5015,Z812,Z812⟩,⟨(R u84 Z1456 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2479,(R Z7414 u94 94),Z2479,Z2479⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z904 u20 20),Z5044,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1573,(R Z6722 u94 94),Z1573,Z1573⟩,⟨(R (R (R u113 Z2521 113) u117 117) u121 121),(R Z7455 u94 94),(R (R (R u113 Z2521 113) u117 117) u121 121),(R (R (R u113 Z2521 113) u117 117) u121 121)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4252 u63 63) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1097,(R (R (R Z5463 u63 63) u93 93) u127 127),Z1097,Z1097⟩,⟨(R u107 Z1828 107),Z6889,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2832,Z7661,Z2832,Z2832⟩⟩,⟨⟨(R Z377 u16 16),Z4624,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1189,(R Z5622 u90 90),Z1189,Z1189⟩,⟨Z2053,(R (R Z7064 u16 16) u118 118),Z2053,Z2053⟩,Z3319⟩,⟨⟨(R Z591 u16 16),(R (R Z4882 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1315,Z5765,Z1315,Z1315⟩,⟨(R u43 Z2225 43),(R (R Z7298 u16 16) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z969 84),(R (R Z5234 u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1620 u93 93) u127 127),(R (R Z6770 u16 16) u94 94),(R (R Z1620 u93 93) u127 127),(R (R Z1620 u93 93) u127 127)⟩,⟨(R u49 Z2579 49),(R Z7531 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4432 u90 90),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1113,(R Z5516 u90 90),Z1113,Z1113⟩,⟨Z1874,(R (R Z6923 u16 16) u94 94),Z1874,Z1874⟩,⟨Z2850,(R Z7702 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z396,(R (R Z4708 u63 63) u127 127),Z396,Z396⟩,⟨Z1209,(R Z5659 u93 93),Z1209,Z1209⟩,⟨Z2069,(R Z7119 u94 94),Z2069,Z2069⟩,Z3378⟩,⟨⟨Z617,Z4933,Z617,Z617⟩,⟨Z1391,Z5791,Z1391,Z1391⟩,⟨(R u43 Z2250 43),(R Z7332 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1025 84),Z5271,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1646 u16 16),Z6812,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2652 u20 20),Z7589,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z326,(R Z4516 u93 93),Z326,Z326⟩,⟨Z1152,(R (R Z5558 u63 63) u127 127),Z1152,Z1152⟩,⟨Z1959,Z6960,Z1959,Z1959⟩,⟨(R (R Z2888 u118 118) u128 128),(R Z7771 u94 94),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨Z474,Z4805,Z474,Z474⟩,⟨(R u84 Z1232 84),(R Z5711 u93 93),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2090,(R Z7178 u16 16),Z2090,Z2090⟩,Z3439⟩,⟨⟨Z758,(R Z4986 u90 90),Z758,Z758⟩,⟨Z1425,Z5819,Z1425,Z1425⟩,⟨(R u45 Z2306 45),(R (R Z7364 u16 16) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3675⟩⟩,⟨⟨⟨Z159,(R (R Z4118 u63 63) u127 127),Z159,Z159⟩,⟨(R u84 Z1041 84),Z5304,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1755,(R Z6851 u94 94),Z1755,Z1755⟩,⟨(R u49 Z2682 49),(R Z7627 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z349,Z4570,Z349,Z349⟩,⟨Z1168,(R (R Z5587 u90 90) u93 93),Z1168,Z1168⟩,⟨Z2018,(R Z7002 u94 94),Z2018,Z2018⟩,⟨(R u64 Z3069 64),(R Z7808 u118 118),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4854 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1255,(R (R (R Z5742 u63 63) u93 93) u127 127),Z1255,Z1255⟩,⟨Z2177,Z7230,Z2177,Z2177⟩,Z3503⟩,⟨⟨(R u78 Z816 78),(R (R Z5020 u63 63) u127 127),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1462 u90 90),(R (R Z5851 u63 63) u127 127),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),Z7418,(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R (R Z5050 u63 63) u127 127),Z908,Z908⟩,⟨Z1578,Z6736,Z1578,Z1578⟩,⟨(R u49 Z2526 49),Z7462,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4356,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1101,(R (R Z5487 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1841,Z6895,Z1841,Z1841⟩,⟨(R (R Z2837 u117 117) u127 127),Z7675,(R (R Z2837 u117 117) u127 127),(R (R Z2837 u117 117) u127 127)⟩⟩,⟨⟨Z381,Z4640,Z381,Z381⟩,⟨Z1193,(R Z5629 u90 90),Z1193,Z1193⟩,⟨Z2057,Z7085,Z2057,Z2057⟩,Z3328⟩,⟨⟨Z597,Z4890,Z597,Z597⟩,⟨Z1324,Z5770,Z1324,Z1324⟩,⟨(R u107 Z2238 107),(R Z7308 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z979,(R (R (R Z5246 u63 63) u90 90) u127 127),Z979,Z979⟩,⟨(R (R Z1624 u93 93) u127 127),Z6780,(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,⟨(R u113 Z2604 113),(R (R Z7535 u94 94) u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4454 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1124,Z5522,Z1124,Z1124⟩,⟨Z1879,Z6933,Z1879,Z1879⟩,⟨(R u64 Z2854 64),(R Z7733 u94 94),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z402,(R (R Z4720 u63 63) u127 127),Z402,Z402⟩,⟨Z1216,(R (R Z5671 u63 63) u127 127),Z1216,Z1216⟩,⟨Z2078,Z7130,Z2078,Z2078⟩,Z3392⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z4961,(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1407,Z5798,Z1407,Z1407⟩,⟨(R u107 Z2270 107),(R Z7336 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4016,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1029 84),(R (R Z5276 u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1668,(R Z6820 u94 94),Z1668,Z1668⟩,⟨(R u84 Z2661 84),(R Z7599 u94 94),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z331,(R Z4534 u93 93),Z331,Z331⟩,⟨Z1156,Z5563,Z1156,Z1156⟩,⟨Z1967,Z6965,Z1967,Z1967⟩,⟨(R (R Z2892 u118 118) u128 128),(R Z7777 u94 94),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R Z485 u14 14),Z4816,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1236,(R (R (R Z5716 u63 63) u93 93) u127 127),Z1236,Z1236⟩,⟨Z2094,Z7192,Z2094,Z2094⟩,Z3464⟩,⟨⟨(R (R Z774 u77 77) u111 111),Z4997,(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨(R Z1434 u20 20),(R (R Z5827 u63 63) u127 127),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2331 45),(R Z7370 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3683⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4206,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1064,(R (R Z5311 u63 63) u127 127),Z1064,Z1064⟩,⟨Z1772,Z6857,Z1772,Z1772⟩,⟨(R Z2755 u62 62),(R Z7643 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z354,Z4580,Z354,Z354⟩,⟨Z1177,(R (R (R Z5597 u63 63) u90 90) u127 127),Z1177,Z1177⟩,⟨Z2029,(R Z7006 u94 94),Z2029,Z2029⟩,⟨(R u122 Z3082 122),(R Z7823 u118 118),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R u107 Z554 107),Z4861,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1279,(R Z5747 u93 93),Z1279,Z1279⟩,⟨(R u122 Z2197 122),Z7242,(R u122 Z2197 122),(R u122 Z2197 122)⟩,Z3519⟩,⟨⟨Z821,Z5029,Z821,Z821⟩,⟨Z1477,Z5857,Z1477,Z1477⟩,⟨(R u49 Z2495 49),(R Z7430 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z934 u90 90),(R (R Z5221 u63 63) u127 127),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1586,Z6745,Z1586,Z1586⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7479 u118 118),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R Z269 u14 14),Z4386,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1105,Z5499,Z1105,Z1105⟩,⟨Z1853,Z6904,Z1853,Z1853⟩,⟨(R u64 Z2842 64),(R Z7688 u94 94),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z386,(R (R Z4672 u63 63) u127 127),Z386,Z386⟩,⟨Z1197,(R Z5640 u90 90),Z1197,Z1197⟩,⟨Z2061,Z7099,Z2061,Z2061⟩,Z3351⟩,⟨⟨Z607,Z4898,Z607,Z607⟩,⟨Z1361,Z5775,Z1361,Z1361⟩,⟨Z2242,(R Z7320 u16 16),Z2242,Z2242⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),Z5254,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u64 Z1629 64),Z6787,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2614 113),Z7568,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z302,Z4474,Z302,Z302⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z5539 u93 93),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1886,Z6938,Z1886,Z1886⟩,⟨(R u64 Z2858 64),(R (R Z7737 u94 94) u118 118),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4746,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1223 u20 20),Z5693,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2082,(R Z7139 u94 94),Z2082,Z2082⟩,Z3399⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4972,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1411,Z5804,Z1411,Z1411⟩,⟨(R u107 Z2274 107),(R (R Z7344 u16 16) u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1033 84),Z5285,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z6830 u94 94),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u84 Z2667 84),Z7605,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z336,(R Z4540 u93 93),Z336,Z336⟩,⟨Z1160,(R (R Z5571 u63 63) u127 127),Z1160,Z1160⟩,⟨(R (R Z1991 u101 101) u110 110),Z6972,(R (R Z1991 u101 101) u110 110),(R (R Z1991 u101 101) u110 110)⟩,⟨(R u122 (R (R Z2996 u90 90) u121 121) 122),(R (R Z7783 u94 94) u118 118),(R u122 (R (R Z2996 u90 90) u121 121) 122),(R u122 (R (R Z2996 u90 90) u121 121) 122)⟩⟩,⟨⟨(R u78 Z498 78),Z4823,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u84 Z1240 84),(R (R (R Z5724 u63 63) u93 93) u127 127),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2098,(R Z7198 u118 118),Z2098,Z2098⟩,Z3489⟩,⟨⟨(R u78 Z806 78),(R Z5007 u93 93),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1446,Z5832,Z1446,Z1446⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7402 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3690⟩⟩,⟨⟨⟨Z178,Z4216,Z178,Z178⟩,⟨Z1071,(R (R Z5432 u90 90) u93 93),Z1071,Z1071⟩,⟨Z1781,Z6864,Z1781,Z1781⟩,⟨(R Z2760 u62 62),(R Z7648 u118 118),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z360,Z4596,Z360,Z360⟩,⟨Z1181,(R (R (R (R Z5607 u63 63) u90 90) u93 93) u127 127),Z1181,Z1181⟩,⟨(R (R Z2044 u101 101) u111 111),Z7038,(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R Z3103 u128 128),(R Z7843 u118 118),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z559,Z4868,Z559,Z559⟩,⟨(R (R Z1304 u90 90) u121 121),Z5754,(R (R Z1304 u90 90) u121 121),(R (R Z1304 u90 90) u121 121)⟩,⟨(R u43 Z2211 43),(R Z7258 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5033,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1521,(R (R Z5865 u63 63) u127 127),Z1521,Z1521⟩,⟨(R u49 Z2500 49),Z7438,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32975 ok32975)
