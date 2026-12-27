import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s31170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846315707) (lf 57349) (lf 57349)) (node (lf 4362330129) (lf 113262784675918) (lf 4362330129) (lf 4362330129)) (node (lf 138001528610987) (lf 6641611585233067819048) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 1071979318001647654) (lf 1728663) (lf 1728663))) (node (node (lf 79791760533807327459983364) (lf 3490079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 837748701971038224) (lf 57727649128485) (lf 57727649128485)) (node (lf 864796144030826654) (lf 927837189206294574) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 876647) (lf 6567707497755597504520) (lf 876647) (lf 876647))) (node (node (lf 87420906365063) (lf 3457353) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122137102) (lf 864774699392434200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 900825487046672448) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 6936777490517815869454) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190661) (lf 3416479) (lf 99516071190661) (lf 99516071190661)) (node (lf 16443154611) (lf 109959216431132) (lf 16443154611) (lf 16443154611)) (node (lf 1712209) (lf 936823495659749384) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 8560090982201348735014) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1597575) (lf 8523817025) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 6198790635077291409424) (lf 352291) (lf 352291)) (node (lf 1423172670715232284) (lf 819747499211669544) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 8120901657) (lf 122609505796144) (lf 8120901657) (lf 8120901657))) (node (node (lf 7379382255801213173892) (lf 3260715) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 79173293703184) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 7527136372163099492404) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 846751500763267080) (lf 1990851) (lf 1990851))) (node (node (lf 7600842271574514024582) (lf 3490133) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176664227982) (lf 810734797835190300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15772278987) (lf 1080969472141819968) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 8560036929110215540756) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 107212987154460) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544503578662) (lf 131949851967516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53331750363153) (lf 1071979316256817164) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584161841) (lf 846774590507466800) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 9463472261) (lf 9463472261)) (node (lf 15369314469) (lf 79171279880208) (lf 15369314469) (lf 15369314469)) (node (lf 35738356211743) (lf 927833890671411240) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 1044957721713770556) (lf 1810587) (lf 1810587))) (node (node (lf 11476787339) (lf 3506485) (lf 11476787339) (lf 11476787339)) (node (lf 15906349227) (lf 6862900447727854010392) (lf 15906349227) (lf 15906349227)) (node (lf 8412670170696942895236) (lf 1080962875072053300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 8781587002582412951560) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288473609) (lf 3309923) (lf 3288473609) (lf 3288473609)) (node (lf 32439150206995) (lf 92367432777756) (lf 32439150206995) (lf 32439150206995)) (node (lf 112713566560397) (lf 112158239883340) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 7674728321559367811092) (lf 16175177957) (lf 16175177957))) (node (node (lf 2080612379) (lf 107213658783784) (lf 2080612379) (lf 2080612379)) (node (lf 12282405017) (lf 783713203023888414) (lf 12282405017) (lf 12282405017)) (node (lf 696403) (lf 1004393986301149204) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 8560145031993947045938) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2617434119) (lf 3227925) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 8855193839290336739344) (lf 100617059360903) (lf 100617059360903)) (node (lf 96114251527134608856825886) (lf 819750796135940142) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6241755165) (lf 1071979320820219984) (lf 6241755165) (lf 6241755165))) (node (node (lf 13758505101) (lf 3277117) (lf 13758505101) (lf 13758505101)) (node (lf 34637904994343) (lf 7379508360984463310872) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729796874309) (lf 864793389479493690) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1044912086343614476) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834789) (lf 864791188308672540) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929465414) (lf 131949851967584) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110620845065368920025317422) (lf 7010609514903689986084) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4228112399) (lf 1080962874132160564) (lf 4228112399) (lf 4228112399)) (node (lf 33539064487979) (lf 7822284265248361283614) (lf 33539064487979) (lf 33539064487979)) (node (lf 8117540287063797563540) (lf 1004417077119418404) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 9003056046445689634876) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 155655) (lf 16443613373) (lf 155655) (lf 155655)) (node (lf 4362313753) (lf 131954482479200) (lf 4362313753) (lf 4362313753)) (node (lf 9224227824150620029082) (lf 7600842277067709333544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023623) (lf 1004407181917274154) (lf 2023623) (lf 2023623))) (node (node (lf 92919001325703) (lf 3227941) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920940892388331929608) (lf 864770299735310352) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 4362592317) (lf 1080959575597514798) (lf 4362592317) (lf 4362592317)) (node (lf 106994141370981130044981282) (lf 9002677715489687502856) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113810124972175) (lf 3457357) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384971431) (lf 927825092565123096) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906121) (lf 918839885556187200) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 8560136005003482988558) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 810731505810817156) (lf 3441023) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573461) (lf 112158239719452) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523155985) (lf 1071979315988381704) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211049) (lf 8560136018197622521894) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1597587) (lf 8121098337) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 7084234350616960499728) (lf 1400995) (lf 1400995)) (node (lf 12685107381) (lf 837761897721184296) (lf 12685107381) (lf 12685107381)) (node (lf 119311240331416) (lf 134155384815664) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 7379454317793767399556) (lf 3440943) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10994736881380117200906) (lf 711652306021744664) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 55531042086981) (lf 900818887963639860) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 7674647250169005228040) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854093) (lf 3424599) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695688721) (lf 927828389891653660) (lf 62125695688721) (lf 62125695688721)) (node (lf 59928820162629) (lf 8855355999663247949896) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 855765297221992468) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282224791) (lf 13087014940) (lf 12282224791) (lf 12282224791)) (node (lf 12282388647) (lf 6715371534432717832222) (lf 12282388647) (lf 12282388647)) (node (lf 132505178595529) (lf 1004396184921784334) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 936852081955274800) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 6198817656675055681552) (lf 15369281669) (lf 15369281669)) (node (lf 69823350956063) (lf 92367433236520) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 1071979319478042684) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3424567) (lf 1155085) (lf 1155085)) (node (lf 15906152589) (lf 711652312464211992) (lf 15906152589) (lf 15906152589)) (node (lf 98531217785703672605851654) (lf 837769594705231926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 6051198665889813790732) (lf 15906676933) (lf 15906676933))) (node (node (lf 79724190736521) (lf 3228009) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 927837185984806940) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130306960629957) (lf 954876377143345230) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974509) (lf 7674593222366639472676) (lf 1974509) (lf 1974509))) (node (node (lf 10671579275) (lf 107213659029544) (lf 10671579275) (lf 10671579275)) (node (lf 12953493673) (lf 7084360459103108497438) (lf 12953493673) (lf 12953493673)) (node (lf 1728659) (lf 950362885400789012) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 8707718990081450033212) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 6862972500923845558288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115691405471) (lf 837765194645454894) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 1071986468652433516) (lf 1826911) (lf 1826911))) (node (node (lf 43431850270731) (lf 3547567) (lf 43431850270731) (lf 43431850270731)) (node (lf 61027123601455) (lf 810731502253277208) (lf 61027123601455) (lf 61027123601455)) (node (lf 99135754527527676485877828) (lf 900822186498523194) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 7231970430594467725324) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 864793387331960860) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644899552838074382) (lf 1004380791356112904) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090799) (lf 8707709969688055742500) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 999886538786652302) (lf 878307492936286266) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 67624193450027) (lf 900806793335734302) (lf 67624193450027) (lf 67624193450027)) (node (lf 729159) (lf 1099000915631702052) (lf 729159) (lf 729159)) (node (lf 8523800631) (lf 8560226106682844512324) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 77978150488493595035746308) (lf 137455329837244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6510092317) (lf 10939777120) (lf 6510092317) (lf 6510092317)) (node (lf 35738222026805) (lf 783718702595293224) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510288981) (lf 1071979318270083114) (lf 6510288981) (lf 6510288981))) (node (node (lf 92918464454789) (lf 3162407) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766217) (lf 918813496874467344) (lf 11342766217) (lf 11342766217)) (node (lf 4362575921) (lf 1080959576537169966) (lf 4362575921) (lf 4362575921)) (node (lf 1876163) (lf 7674584199774221926408) (lf 1876163) (lf 1876163))) (node (node (lf 96217938911367) (lf 3457359) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105872015) (lf 1080947480969609240) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262138234951729288) (lf 954868680561950784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110232232) (lf 738671705970737172) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 954862087250813060) (lf 878294295977984016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148056213) (lf 113257751363612) (lf 12148056213) (lf 12148056213)) (node (lf 62128917192783) (lf 1004392886252634124) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 8560226090190170095654) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 55528088969221) (lf 684626316653428752) (lf 55528088969221) (lf 55528088969221)) (node (lf 1581245) (lf 8855301938875533361192) (lf 1581245) (lf 1581245)) (node (lf 1007691) (lf 1062972119552196658) (lf 1007691) (lf 1007691))) (node (node (lf 2885804043) (lf 3211569) (lf 2885804043) (lf 2885804043)) (node (lf 12550758539) (lf 864774695634042904) (lf 12550758539) (lf 12550758539)) (node (lf 117111747322053) (lf 918833288486420532) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 8560136001704948105224) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898505) (lf 3391835) (lf 44531361898505) (lf 44531361898505)) (node (lf 11216124835161333678120) (lf 86869471903772) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 100344827939109294114947140) (lf 109959216627784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 9002812830075578630164) (lf 1941613) (lf 1941613))) (node (node (lf 10330573011789929414664) (lf 13087211548) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819292311) (lf 8855193846986918133790) (lf 12819292311) (lf 12819292311)) (node (lf 114912724066449) (lf 1004406080526581774) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507124990184) (lf 1098981670956531760) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 711647912404434960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576082975) (lf 6862999539014284247086) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 1004417078864248894) (lf 1663131) (lf 1663131))) (node (node (lf 9887580933094851559428) (lf 3359035) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129753781928076) (lf 756688308335345688) (lf 129753781928076) (lf 129753781928076)) (node (lf 15503843527) (lf 927841587252805686) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 8559955859918876213260) (lf 15369543845) (lf 15369543845))) (node (node (lf 79724123619464) (lf 3195245) (lf 79724123619464) (lf 79724123619464)) (node (lf 133603213615283) (lf 95665967710236) (lf 133603213615283) (lf 133603213615283)) (node (lf 8117504253868195217548) (lf 1080977168320561230) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941709) (lf 801730896981262372) (lf 1941709) (lf 1941709))) (node (node (lf 837756402512576650) (lf 95668451147822) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105565331554472) (lf 7084369466302363254814) (lf 105565331554472) (lf 105565331554472)) (node (lf 102762974726248130400632900) (lf 1062972117538930708) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 8707746011679214305340) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 783705508053106704) (lf 1384489) (lf 1384489)) (node (lf 105015911309487) (lf 864786794020339758) (lf 105015911309487) (lf 105015911309487)) (node (lf 778271) (lf 6124949611188743929864) (lf 778271) (lf 778271))) (node (node (lf 43432789811215) (lf 3260741) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049810471) (lf 819738701508034584) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 102262635233338) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 8781496932788888633356) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524299797) (lf 102263037575196) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405666967695) (lf 1004396184519131144) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407143362735) (lf 8560226089090658467876) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 8191210140077751713934) (lf 105564055797824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124557991190806554) (lf 8855392005370522796062) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 581655) (lf 1004400584578973734) (lf 581655) (lf 581655)) (lf 8121131113)))) (node (node (node (node (lf 1335429) (lf 8523735103) (lf 1335429) (lf 1335429)) (node (lf 6510092305) (lf 131954482593904) (lf 6510092305) (lf 6510092305)) (node (lf 11658630518499585720348) (lf 810740299956912168) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6510288969) (lf 122608163455024) (lf 6510288969) (lf 6510288969))) (node (node (lf 92919001391241) (lf 3457321) (lf 92919001391241) (lf 92919001391241)) (node (lf 15637749925) (lf 954842293893496848) (lf 15637749925) (lf 15637749925)) (node (lf 12953575613) (lf 837768493180338228) (lf 12953575613) (lf 12953575613)) (node (lf 1892547) (lf 7674593206973476683784) (lf 1892547) (lf 1892547))) (node (node (lf 7600770206283894702214) (lf 3375445) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 855780147877691534) (lf 1080947481909264408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5302231115) (lf 1080969471202164800) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 7231862348601457147924) (lf 7315742763) (lf 7315742763))) (node (node (lf 3691175955) (lf 878300893584719896) (lf 3691175955) (lf 3691175955)) (node (lf 134702322458773) (lf 131948912312348) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535388905489) (lf 1004406080392364044) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584194641) (lf 7674692304856976687146) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 810727101253779472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356244527) (lf 8855355982071061905448) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827037) (lf 950367286131720252) (lf 1827037) (lf 1827037))) (node (node (lf 10403029131) (lf 3162419) (lf 10403029131) (lf 10403029131)) (node (lf 12684976293) (lf 83570937004056) (lf 12684976293) (lf 12684976293)) (node (lf 117111747289221) (lf 1080962874132398132) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 7674701293364533772296) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175837705) (lf 3318163) (lf 26939175837705) (lf 26939175837705)) (node (lf 11216124835161333628944) (lf 864783491727163420) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 100344827939109294114897932) (lf 954875277631717452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639371844329701452) (lf 8781496937186935144468) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 10268876937) (lf 107212987695134) (lf 10268876937) (lf 10268876937)) (node (lf 105015642841255) (lf 6715398556030482104350) (lf 105015642841255) (lf 105015642841255)) (node (lf 941365585509941392) (lf 1044957718626762766) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132506990739664) (lf 1071986461069115440) (lf 132506990739664) (lf 132506990739664)))) (node (node (node (lf 1006706695) (lf 3326221) (lf 1006706695) (lf 1006706695)) (node (lf 100617059377319) (lf 7084306408210998558736) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216672815) (lf 810743598491795502) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321749) (lf 1099000917376532542) (lf 6510321749) (lf 6510321749))) (node (node (lf 112709673787531) (lf 3522875) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189349415) (lf 783709906099617816) (lf 26941189349415) (lf 26941189349415)) (node (lf 1646665) (lf 100064014630966) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 8560036924712169029644) (lf 7986864231) (lf 7986864231))) (node (node (lf 114358941221000) (lf 3342701) (lf 114358941221000) (lf 114358941221000)) (node (lf 8929043885775664726162) (lf 1080962874132037660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 1080980466855444564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856700463) (lf 1098968476816900132) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 4093878285) (lf 107214061633582) (lf 4093878285) (lf 4093878285)) (node (lf 105565197238424) (lf 7084387480700872769566) (lf 105565197238424) (lf 105565197238424)) (node (lf 134704738771093) (lf 1004400584444756004) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662517) (lf 8781587031169715273788) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 40133852274697) (lf 3522845) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663433) (lf 8855247882485865283600) (lf 26940786663433) (lf 26940786663433)) (node (lf 7084410014100092207262) (lf 918829989951537198) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 843877) (lf 8559919828922833928200) (lf 843877) (lf 843877))) (node (node (lf 81605370723245044522893318) (lf 3293511) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61027123585063) (lf 837753101628162072) (lf 61027123585063) (lf 61027123585063)) (node (lf 119311039013061) (lf 102263038083130) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205487820840) (lf 6936714440123032567822) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 83418980840616371454885892) (lf 3449251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363716799950764670996) (lf 105561169854492) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8191291231262545068174) (lf 1004406080123928584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317913600174) (lf 936839987327270950) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 6509813789) (lf 105564056043584) (lf 6509813789) (lf 6509813789)) (node (lf 103916399648923) (lf 86869875097630) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777863) (lf 1004410480183771174) (lf 1777863) (lf 1777863)) (lf 8523833403))))) (node (node (node (node (node (lf 90117) (lf 16846332141) (lf 90117) (lf 90117)) (node (lf 6509813777) (lf 113262784872526) (lf 6509813777) (lf 6509813777)) (node (lf 102816351084699) (lf 6715398561528040243240) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 1099000915765919782) (lf 1827015) (lf 1827015))) (node (node (lf 79791760605864921497911300) (lf 3277089) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 837748703581650960) (lf 57727112224777) (lf 57727112224777)) (node (lf 860289795624386718) (lf 954858784957300782) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 942183) (lf 6936642379230459625480) (lf 942183) (lf 942183))) (node (node (lf 96216999387271) (lf 3375437) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943849737030778894) (lf 864774699795087384) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128107668971721) (lf 918839883542921280) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 7010609502809062080526) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117108257235077) (lf 3359103) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859460787) (lf 109959619084316) (lf 134702859460787) (lf 134702859460787)) (node (lf 44535523156041) (lf 1004417075240370184) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211053) (lf 7010609516003201613862) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 1204363) (lf 8523751521) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 6420151563962208682000) (lf 417827) (lf 417827)) (node (lf 12953559227) (lf 819747499614322728) (lf 12953559227) (lf 12953559227)) (node (lf 14564368585) (lf 127558314950704) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379454313395251101828) (lf 3309867) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994520702000933650442) (lf 1080943083460100112) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1663171) (lf 864790090944610356) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 936823494652854280) (lf 1990819) (lf 1990819))) (node (node (lf 1187857) (lf 3539285) (lf 1187857) (lf 1187857)) (node (lf 26941189333009) (lf 819741997224149020) (lf 26941189333009) (lf 26941189333009)) (node (lf 13893197963) (lf 105561572966464) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 7010528441314304147476) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282175639) (lf 107213658325020) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578646) (lf 8456699932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 101553901283135817486237712) (lf 1099000914021089292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 1098976173398310960) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 1080943082922541072) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823350956087) (lf 954855486422417448) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 1062965523153518652) (lf 1827019) (lf 1827019))) (node (node (lf 13624270987) (lf 3522869) (lf 13624270987) (lf 13624270987)) (node (lf 15906201741) (lf 7084261376612771282968) (lf 15906201741) (lf 15906201741)) (node (lf 8412670172895966150788) (lf 98964503199796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 9002947931467330224136) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435957257) (lf 3342691) (lf 5435957257) (lf 5435957257)) (node (lf 92484965266054652776169490) (lf 810743593928343580) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912724033677) (lf 112158642536524) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 747687701318516772) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3959660571) (lf 1080956280485314600) (lf 3959660571) (lf 3959660571)) (node (lf 12953510057) (lf 8855220868584682405918) (lf 12953510057) (lf 12953510057)) (node (lf 1745107) (lf 1004396185324437524) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 7231979464182001549372) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 756683910288834576) (lf 127005875364007) (lf 127005875364007)) (node (lf 96114251527134608588390430) (lf 819750797746552878) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832804045) (lf 1062977070374420584) (lf 14832804045) (lf 14832804045))) (node (node (lf 13758472325) (lf 3326269) (lf 13758472325) (lf 13758472325)) (node (lf 26941189316623) (lf 7527082313574408159256) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120437257) (lf 8855301948771138011194) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1071933684510490636) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3342703) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 100062001020956) (lf 33538661834773) (lf 33538661834773)) (node (lf 100948774286038799349235726) (lf 8456700000) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110621361578709332567638062) (lf 7231970443788607258660) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86441664369572064459407374) (lf 107214464286772) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064422427) (lf 864777996316704798) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003002018649834406036) (lf 1044957720103157796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 8781713131959281877052) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548871) (lf 16443482301) (lf 548871) (lf 548871)) (node (lf 6509797401) (lf 10939727968) (lf 6509797401) (lf 6509797401)) (node (lf 9224227824150619963546) (lf 783718700582027304) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1630359) (lf 1004410480452206634) (lf 1630359) (lf 1630359))) (node (node (lf 110511187370119) (lf 3260709) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342766245) (lf 864770301345923088) (lf 11342766245) (lf 11342766245)) (node (lf 4362592305) (lf 95665565466670) (lf 4362592305) (lf 4362592305)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581))) (node (node (lf 113811198713999) (lf 3359055) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904783) (lf 954846690329395224) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560262142083443769540) (lf 927847082797678656) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461640) (lf 8707709957593427836942) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 954846693886673028) (lf 3473791) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685058213) (lf 112158642372636) (lf 12685058213) (lf 12685058213)) (node (lf 53331750412361) (lf 1099000913752653832) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 8707709970787567370278) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 7158066364012550996100) (lf 8121098305) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 684626314640162832) (lf 1466531) (lf 1466531)) (node (lf 1548475) (lf 837761898123837480) (lf 1548475) (lf 1548475)) (node (lf 778333) (lf 1004406082942500914) (lf 778333) (lf 778333))) (node (node (lf 1138699) (lf 3457327) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 756688302966538264) (lf 12550791339) (lf 12550791339)) (node (lf 97926681079912863791333380) (lf 8855337974269622157364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 7010609499510527197192) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898509) (lf 3473751) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416572945) (lf 954849988058529820) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535388872717) (lf 927851480844189768) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 1098959680723877908) (lf 16846250155) (lf 16846250155))) (node (node (lf 6715326495144419672198) (lf 131954482479132) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388631) (lf 6862945487022662680606) (lf 12282388631) (lf 12282388631)) (node (lf 114912858284177) (lf 122605076348942) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107217) (lf 1044938474622779440) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 6420178585559972954128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576148527) (lf 1080956277599633448) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 1098994320172548156) (lf 2056403) (lf 2056403))) (node (node (lf 15944059559947) (lf 3473719) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906349197) (lf 6862945483724127797272) (lf 15906349197) (lf 15906349197)) (node (lf 13893181639) (lf 864791190456238134) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 6124985642184786214924) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 3309929) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031319406406267060242) (lf 95663954444316) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121509793800333) (lf 1080977167783559246) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 8560036937906308562980) (lf 16175177933) (lf 16175177933))) (node (node (lf 12550660251) (lf 810743594935025710) (lf 12550660251) (lf 12550660251)) (node (lf 12953493657) (lf 810734800788160542) (lf 12953493657) (lf 12953493657)) (node (lf 1744981) (lf 1004407180440879124) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8781505966376422457404) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 7600842263873569800208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691372719) (lf 837765196256067630) (lf 106115691372719) (lf 106115691372719)) (node (lf 794719) (lf 1099008066416705644) (lf 794719) (lf 794719))) (node (node (lf 25839664226311) (lf 3178821) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026184060943) (lf 8855247886883911794712) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135164195684672269221896) (lf 918836585008037946) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 7674692288364302270476) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 3228021) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 102261024309276) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967755) (lf 1004384089891045384) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 8781496945983028166692) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 999903581552459926) (lf 107214866743354) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94902964506261946789871642) (lf 918821191845249054) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 729111) (lf 1004396186532397094) (lf 729111) (lf 729111)) (lf 16577880247)))) (node (node (node (node (lf 1106053) (lf 137454792966332) (lf 1106053) (lf 1106053)) (node (lf 4362280977) (lf 8456503363) (lf 4362280977) (lf 4362280977)) (node (lf 35738222026781) (lf 6862999535715749363752) (lf 35738222026781) (lf 35738222026781)) (node (lf 5973385289) (lf 1099000916034355242) (lf 5973385289) (lf 5973385289))) (node (node (lf 110510650499205) (lf 3211559) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637749927) (lf 918813497277120528) (lf 15637749927) (lf 15637749927)) (node (lf 4362575921) (lf 95665968316462) (lf 4362575921) (lf 4362575921)) (node (lf 1876131) (lf 8560027915313891016712) (lf 1876131) (lf 1876131))) (node (node (lf 113810124955783) (lf 3490127) (lf 113810124955783) (lf 113810124955783)) (node (lf 131404458746023) (lf 83570937561112) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443769480) (lf 8855392024062220468288) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992018976014504) (lf 6567779561946705330196) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1237015) (lf 107212048171024) (lf 1237015) (lf 1237015)) (node (lf 16443154597) (lf 116554675683356) (lf 16443154597) (lf 16443154597)) (node (lf 53331750412305) (lf 1004393985764278284) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194665) (lf 9003056034351061729318) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 4630585349) (lf 4630585349)) (node (lf 10773132748219717271556) (lf 711647907975233552) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1548469) (lf 864783495485456424) (lf 1548469) (lf 1548469)) (node (lf 614427) (lf 1071979318806954034) (lf 614427) (lf 614427))) (node (node (lf 2885902347) (lf 3244337) (lf 2885902347) (lf 2885902347)) (node (lf 15772115115) (lf 954846689523630104) (lf 15772115115) (lf 15772115115)) (node (lf 125908377215173) (lf 927840485727911988) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 8707709954294892953608) (lf 7852630117) (lf 7852630117))) (node (node (lf 3288473615) (lf 3440987) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 86869874556956) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 100344237589254090412032012) (lf 109959619280968) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639371844329750628) (lf 7231970434992514236436) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 84122774184073) (lf 10939777052) (lf 84122774184073) (lf 84122774184073)) (node (lf 16577454263) (lf 756691606870229022) (lf 16577454263) (lf 16577454263)) (node (lf 132505178579089) (lf 1004407180038225934) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919587536) (lf 1044949469739221040) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952419553314) (lf 8855148803294062952464) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216705583) (lf 7822230230848925761582) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056347) (lf 1044957721847988286) (lf 2056347) (lf 2056347))) (node (node (lf 9887797105876965343236) (lf 3391803) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129754989936780) (lf 6641611576436974796824) (lf 129754989936780) (lf 129754989936780)) (node (lf 13893165191) (lf 954863183003811894) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 6936714439023520940044) (lf 1892455) (lf 1892455))) (node (node (lf 936828446616682632) (lf 3244397) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133603213598867) (lf 864790088797028380) (lf 133603213598867) (lf 133603213598867)) (node (lf 8707800064226900869260) (lf 1080980466318442580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 846766893926055972) (lf 1957999) (lf 1957999))) (node (node (lf 4093878299) (lf 95663954616366) (lf 4093878299) (lf 4093878299)) (node (lf 105565331554456) (lf 7600878300367170224158) (lf 105565331554456) (lf 105565331554456)) (node (lf 102762089264516544363790356) (lf 1004393987374891044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724918087124272316468) (lf 8781532987974186729532) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663461) (lf 783705508455759888) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911309471) (lf 864786794422992942) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 630578717843881992) (lf 1827023) (lf 1827023))) (node (node (lf 43433863553039) (lf 3293509) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770743823) (lf 819738703118647320) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107132035271) (lf 102263037886522) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 6567707501054132387854) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801155093) (lf 3375481) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 954868679756480540) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532717199) (lf 122604673695752) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913796814) (lf 9003056033251550101540) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080612377) (lf 107215269396544) (lf 2080612377) (lf 2080612377)) (node (lf 105016045559987) (lf 954849990877544478) (lf 105016045559987) (lf 105016045559987)) (node (lf 974871) (lf 950362886608748582) (lf 974871) (lf 974871)) (lf 13872496543863466164312)))) (node (node (node (node (lf 1597573) (lf 115457101795695841518534718) (lf 1597573) (lf 1597573)) (node (lf 10625756967207314882576) (lf 13087260792) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1423172670715281460) (lf 810740300359565352) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 8120967257) (lf 122608297689136) (lf 8120967257) (lf 8120967257))) (node (node (lf 110511187435657) (lf 3162411) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447385737) (lf 954842294296150032) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953567420) (lf 8855274923874838855732) (lf 12953567420) (lf 12953567420)) (node (lf 1892515) (lf 8560036922513145774088) (lf 1892515) (lf 1892515))) (node (node (lf 7600842263877932630150) (lf 3391829) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260774) (lf 83571340410904) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13893214411) (lf 105561170116672) (lf 13893214411) (lf 13893214411)) (node (lf 7449960523) (lf 8560027921910960783380) (lf 7449960523) (lf 7449960523))) (node (node (lf 3691241495) (lf 107212585041944) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 8053850140) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 1004410478438940684) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194609) (lf 8560136020396645777450) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 837748699420655632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356244511) (lf 918826691416653864) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 1004410481660166204) (lf 1810643) (lf 1810643))) (node (node (lf 11476770955) (lf 3227955) (lf 11476770955) (lf 11476770955)) (node (lf 11476967565) (lf 83571339657240) (lf 11476967565) (lf 11476967565)) (node (lf 8412670172896167502018) (lf 98964100350004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 7674728314962298044424) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361882121) (lf 3514795) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 92365419511836) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 954875279242330188) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873101) (lf 9002857866071852417044) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14563877013) (lf 107212987891742) (lf 14563877013) (lf 14563877013)) (node (lf 9076653868811560468630) (lf 6862972508620426952734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080978823360118928) (lf 1062972117136277518) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1990771) (lf 8560136024794692288562) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 2617319431) (lf 2617319431)) (node (lf 96218610196615) (lf 7527028265980833103888) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823216672799) (lf 810743598894448686) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321693) (lf 1062972120760156228) (lf 6510321693) (lf 6510321693))) (node (node (lf 13758472331) (lf 3178813) (lf 13758472331) (lf 13758472331)) (node (lf 34637904994347) (lf 783709906502271000) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729259987013) (lf 1080963974181027894) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 8781397853597086302220) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (node (lf 8929061900174174208146) (lf 98964099989532) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1695823) (lf 1080980467258097748) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 6936777502612443775012) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 33537050976269) (lf 95668451393582) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 837756398552432670) (lf 1531963) (lf 1531963)) (node (lf 121510330671253) (lf 950362886474530852) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 9002947960054632546364) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 40134926016521) (lf 3359007) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128487) (lf 810727105817378832) (lf 57727649128487) (lf 57727649128487)) (node (lf 864796144299327662) (lf 927837187193028654) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 876645) (lf 639585917098639368) (lf 876645) (lf 876645))) (node (node (lf 87420906365067) (lf 3375433) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049777679) (lf 837753102030815256) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 6936723447322287325198) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516071190675) (lf 3539321) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058227) (lf 105561572507676) (lf 12685058227) (lf 12685058227)) (node (lf 8781650092566125297806) (lf 1004407179635572744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317645164718) (lf 1044926379994775590) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2080579601) (lf 107215269642304) (lf 2080579601) (lf 2080579601)) (node (lf 138001394393267) (lf 1080950780041494558) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023641) (lf 1004417077253636134) (lf 2023641) (lf 2023641)) (lf 2056435))))) (node (node (node (node (node (lf 155653) (lf 16846332093) (lf 155653) (lf 155653)) (node (lf 6510092319) (lf 113262784921678) (lf 6510092319) (lf 6510092319)) (node (lf 7010609527555859234970) (lf 6862972514117985091624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023647) (lf 122606955397162) (lf 2023647) (lf 2023647))) (node (node (lf 84122371432583) (lf 3178789) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128457) (lf 837748703984304144) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 954858786567913518) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 7010429355525432049672) (lf 942187) (lf 942187))) (node (node (lf 113809185431687) (lf 3391821) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015105904807) (lf 900803494800850968) (lf 105015105904807) (lf 105015105904807)) (node (lf 119311039013001) (lf 8855355995265201438784) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388457) (lf 7231970431693979353102) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 112156629106716) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412365) (lf 1044957718224109576) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 7231970444888118886438) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1597579) (lf 8523751489) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 6641512492847125954576) (lf 1351843) (lf 1351843)) (node (lf 12953559227) (lf 7084387486198430908456) (lf 12953559227) (lf 12953559227)) (node (lf 14564368537) (lf 129757338239024) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454317793297612932) (lf 3326251) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736881380318601250) (lf 1080943083862753296) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1613893) (lf 864790092555223092) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 1044909887320358920) (lf 1597603) (lf 1597603))) (node (node (lf 9346855575561) (lf 3359063) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695688745) (lf 837756396002066460) (lf 62125695688745) (lf 62125695688745)) (node (lf 8634004080183119200394) (lf 7600977402648716738632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 801722100888240148) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546515) (lf 107215269134364) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503480342) (lf 6420223629252828135454) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 114912858317001) (lf 1004392886386851854) (lf 114912858317001) (lf 114912858317001)) (node (lf 7583965233) (lf 855787287454646320) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 79172890492944) (lf 12148056197) (lf 12148056197)) (node (lf 35738356146207) (lf 1080956277062631464) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056415) (lf 1062972120223285308) (lf 2056415) (lf 2056415))) (node (node (lf 11476885643) (lf 3359031) (lf 11476885643) (lf 11476885643)) (node (lf 12684927117) (lf 711652310450946072) (lf 12684927117) (lf 12684927117)) (node (lf 1630279) (lf 7084387493895012302902) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 639588116121894924) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 3178857) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319406406334308386) (lf 837765192095219740) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510062301325) (lf 1080976068808933452) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177957) (lf 6567788577942053109796) (lf 16175177957) (lf 16175177957))) (node (node (lf 3959676955) (lf 92369916461096) (lf 3959676955) (lf 3959676955)) (node (lf 12953510041) (lf 783713205037154334) (lf 12953510041) (lf 12953510041)) (node (lf 1728707) (lf 122605479002132) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 7674701321951836094524) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 3293461) (lf 10134560903) (lf 10134560903)) (node (lf 127005338427527) (lf 756683910691487760) (lf 127005338427527) (lf 127005338427527)) (node (lf 106115691405495) (lf 819750798149206062) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810645) (lf 1071984269629177960) (lf 1810645) (lf 1810645))) (node (node (lf 918813498284261508) (lf 3162431) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026184060967) (lf 7600869289869380583448) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259970569) (lf 864793391090106426) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 6936777489418304241676) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 3457393) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299827) (lf 100063611633692) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929465358) (lf 131949852033136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110621361578709332299202606) (lf 7674692301558441803812) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 105014032031887) (lf 107214598307894) (lf 105014032031887) (lf 105014032031887)) (node (lf 67624059232299) (lf 864777997927317534) (lf 67624059232299) (lf 67624059232299)) (node (lf 9003002017000365523092) (lf 1062972118612672548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 7674728344649111994430) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 155659) (lf 137455329968348) (lf 155659) (lf 155659)) (node (lf 4362313745) (lf 13087211616) (lf 4362313745) (lf 4362313745)) (node (lf 9224218816401005428890) (lf 8855220874082240544808) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023575) (lf 1004417077522071594) (lf 2023575) (lf 2023575))) (node (node (lf 110512261111943) (lf 3309861) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 864770301748576272) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592305) (lf 95665968119854) (lf 4362592305) (lf 4362592305)) (node (lf 1925349) (lf 738665108900970504) (lf 1925349) (lf 1925349))) (node (node (lf 96217938911371) (lf 3408207) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458746027) (lf 954846691940007960) (lf 131404458746027) (lf 131404458746027)) (node (lf 7969930299079227113608) (lf 927847084408291392) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461608) (lf 8781496933888400261134) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 954862087250813074) (lf 107212047613968) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685058197) (lf 113256140750876) (lf 12685058197) (lf 12685058197)) (node (lf 62127843434569) (lf 1004380791624548364) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211025) (lf 8781496947082539794470) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1089541) (lf 8120967233) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 8855121781696298680336) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 7527136365566029725736) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 1004407182454145074) (lf 761931) (lf 761931))) (node (node (lf 1006739467) (lf 3506479) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 783709901133414424) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 900818889976905780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 7231970428395444469768) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140973577) (lf 3490135) (lf 1140973577) (lf 1140973577)) (node (lf 62125695639569) (lf 86867861291036) (lf 62125695639569) (lf 62125695639569)) (node (lf 59928820162573) (lf 8855365006862502707272) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 6936777493816350752788) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 10939727900) (lf 1253401) (lf 1253401)) (node (lf 16577388723) (lf 7084306415907579953182) (lf 16577388723) (lf 16577388723)) (node (lf 132505178595473) (lf 1004400582968360974) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 1062952873400696880) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 6862900443329807499280) (lf 1368103) (lf 1368103)) (node (lf 34638576148511) (lf 1080956278002286632) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 1099000917242314812) (lf 1728667) (lf 1728667))) (node (node (lf 15944059559941) (lf 3506487) (lf 15944059559941) (lf 15944059559941)) (node (lf 103365502861452) (lf 756688306724732952) (lf 103365502861452) (lf 103365502861452)) (node (lf 15503794375) (lf 864791192469504054) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 666609713886167052) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 3342697) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619602099) (lf 1080959575597105180) (lf 102816619602099) (lf 102816619602099)) (node (lf 130305886822541) (lf 113257751511118) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 9002758795676143108132) (lf 15906676941) (lf 15906676941))) (node (node (lf 12550627475) (lf 878300895061114926) (lf 12550627475) (lf 12550627475)) (node (lf 12148088985) (lf 810734802801426462) (lf 12148088985) (lf 12148088985)) (node (lf 64327672045589) (lf 1004410478975811604) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306159701) (lf 7674728343549600366652) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 11208351879) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 783705506442493968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691372703) (lf 837765196658720814) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 5239505895649074839560) (lf 778319) (lf 778319))) (node (node (lf 43431850270727) (lf 3195205) (lf 43431850270727) (lf 43431850270727)) (node (lf 34637770743847) (lf 810731503863889944) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135754527527676485877768) (lf 954865382027067450) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 8560136003903971360780) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 3277173) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538661720085) (lf 1080966172666970140) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858300559) (lf 1004392885984198664) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058031) (lf 9002857874867945439268) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 999903581552459918) (lf 107214866939962) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 94905178124558541550665754) (lf 927828393113272350) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 680007) (lf 116009617195046) (lf 680007) (lf 680007)) (lf 16577781943)))) (node (node (node (node (lf 1138821) (lf 1126034063100707004) (lf 1138821) (lf 1138821)) (node (lf 6509764625) (lf 13087260768) (lf 6509764625) (lf 6509764625)) (node (lf 33539064504349) (lf 810740298346299432) (lf 33539064504349) (lf 33539064504349)) (node (lf 8120901717) (lf 122607492284464) (lf 8120901717) (lf 8120901717))) (node (node (lf 110511187370117) (lf 3227943) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402121) (lf 8855364976076177129488) (lf 128104447402121) (lf 128104447402121)) (node (lf 532541) (lf 819754094670823476) (lf 532541) (lf 532541)) (node (lf 1925351) (lf 747672308155727880) (lf 1925351) (lf 1925351))) (node (node (lf 113811198828687) (lf 3539279) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384938639) (lf 83571340214296) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 954868682172563520) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 6936714443421567451156) (lf 1925227) (lf 1925227))) (node (node (lf 2080579607) (lf 107212584484888) (lf 2080579607) (lf 2080579607)) (node (lf 16443154581) (lf 116556286296092) (lf 16443154581) (lf 16443154581)) (node (lf 53331750395977) (lf 122604942131212) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 846770192460939306) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599102173218) (lf 756683904920027152) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1564735) (lf 864783495888109608) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 1099000916571226162) (lf 1007643) (lf 1007643))) (node (node (lf 5033517067) (lf 3260721) (lf 5033517067) (lf 5033517067)) (node (lf 129205167055019) (lf 83569326391320) (lf 129205167055019) (lf 129205167055019)) (node (lf 117111478853765) (lf 927840487741177908) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 8781496930589865377800) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398543) (lf 3490139) (lf 44533509398543) (lf 44533509398543)) (node (lf 11216124835161333678096) (lf 783718697226534940) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 100344827885064449117683724) (lf 927853679867445324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429734148749317144652) (lf 7674692292762348781588) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268893333) (lf 13087260700) (lf 10268893333) (lf 10268893333)) (node (lf 12282290327) (lf 756691607272882206) (lf 12282290327) (lf 12282290327)) (node (lf 132505178546321) (lf 1004410478573158414) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507124990160) (lf 1062977062656868400) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 7231862348606289805445) (lf 3260685) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 711647914015047696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705567) (lf 810743596881182766) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 1062972120357503038) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9887797112474035109892) (lf 3440955) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 129754989887628) (lf 7084333434206809341976) (lf 129754989887628) (lf 129754989887628)) (node (lf 15503777927) (lf 1080963973644025910) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 747674507178983436) (lf 7449944167) (lf 7449944167))) (node (node (lf 114358941237388) (lf 3260781) (lf 114358941237388) (lf 114358941237388)) (node (lf 6863008549520194945170) (lf 918833285130780700) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707854109071898132620) (lf 116556286394452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574799) (lf 936838887815643172) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1946329101) (lf 107214061436974) (lf 1946329101) (lf 1946329101)) (node (lf 100067639099544) (lf 819742000042917918) (lf 100067639099544) (lf 100067639099544)) (node (lf 102762974726248130400632852) (lf 1004396186398179364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 8560226102284798001212) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 7305658333200028598407) (lf 3440925) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 6862999522521609830416) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015911243935) (lf 918829987938271278) (lf 105015911243935) (lf 105015911243935)) (node (lf 1826975) (lf 6936606350433440595976) (lf 1826975) (lf 1826975))) (node (node (lf 43433863667727) (lf 3342661) (lf 43433863667727) (lf 43433863667727)) (node (lf 61027123585067) (lf 819738703521300504) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912455614601) (lf 1080966173204283450) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 6936642382528994508814) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801187861) (lf 3408249) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716799950764785700) (lf 105559559241756) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 131405532684431) (lf 846751502306869256) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080995317913796782) (lf 6936741474914936373286) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2080612369) (lf 105564055994432) (lf 2080612369) (lf 2080612369)) (node (lf 105016045559979) (lf 1080950779504492574) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038938879508502) (lf 1004406082137194534) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2056315)))) (node (node (node (node (lf 1138823) (lf 8523817073) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 684626310076760080) (lf 303139) (lf 303139)) (node (lf 1423172670715281436) (lf 6863008542915004121128) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 6510288921) (lf 116011630624816) (lf 6510288921) (lf 6510288921))) (node (node (lf 110512261177481) (lf 3195179) (lf 110512261177481) (lf 110512261177481)) (node (lf 15637749897) (lf 1080943082923098128) (lf 15637749897) (lf 15637749897)) (node (lf 565315) (lf 837768494790950964) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 6936741458422261956616) (lf 1990891) (lf 1990891))) (node (node (lf 7600842271574581174410) (lf 3424597) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1071952929991475342) (lf 756691601501437980) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15772262603) (lf 105561572769856) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 9002749779680795328532) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893331) (lf 107212585238552) (lf 10268893331) (lf 10268893331)) (node (lf 34638307680295) (lf 8456503324) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750395921) (lf 1004417075508805644) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722499121) (lf 8707709972986590625834) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 4630683653) (lf 4630683653)) (node (lf 12148088997) (lf 864770297587531792) (lf 12148088997) (lf 12148088997)) (node (lf 69823350956091) (lf 927833888658145320) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 1004417078730031164) (lf 1810635) (lf 1810635))) (node (node (lf 13624254603) (lf 3277107) (lf 13624254603) (lf 13624254603)) (node (lf 15906201765) (lf 6198817661073102192664) (lf 15906201765) (lf 15906201765)) (node (lf 7822338331541218279556) (lf 98964503003188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 8560226073697495678984) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288473613) (lf 3162467) (lf 3288473613) (lf 3288473613)) (node (lf 32439284441139) (lf 1080956277062172700) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724082829) (lf 954875279644983372) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 8781505944386189901844) (lf 15906726093) (lf 15906726093))) (node (node (lf 14563877001) (lf 107212987940894) (lf 14563877001) (lf 14563877001)) (node (lf 12953510069) (lf 7084333437505344225310) (lf 12953510069) (lf 12953510069)) (node (lf 1080978823360086160) (lf 1071979316391034894) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7852679219) (lf 8781496953679609561138) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4764803079) (lf 3244303) (lf 4764803079) (lf 4764803079)) (node (lf 127005338443943) (lf 7600815242275805528080) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216607263) (lf 6863008546213539004462) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 1099000917779185732) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731940485) (lf 3195197) (lf 9731940485) (lf 9731940485)) (node (lf 26941189349391) (lf 6715425574329711493144) (lf 26941189349391) (lf 26941189349391)) (node (lf 40136939708425) (lf 1080963974583681078) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 6936741460621285212172) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422724115) (lf 3211631) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 98964502642716) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028331806735) (lf 116556689244244) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 8560090981101837107236) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 85837127663780156267462668) (lf 98966986031156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638710399027) (lf 837756400163045406) (lf 34638710399027) (lf 34638710399027)) (node (lf 134704470204565) (lf 1004406082002976804) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 8707908141265799938108) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 40134926082057) (lf 3408159) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 810727106220032016) (lf 57727112241161) (lf 57727112241161)) (node (lf 864796144299327646) (lf 8855364992568851546158) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942181) (lf 6936615357632695353352) (lf 942181) (lf 942181))) (node (node (lf 96216999387275) (lf 3408201) (lf 96216999387275) (lf 96216999387275)) (node (lf 61027123585039) (lf 7822284261949826400280) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912455598217) (lf 900825485033406528) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 6936741461720796839950) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170917) (lf 109957605818396) (lf 12148170917) (lf 12148170917)) (node (lf 8781650092566125265038) (lf 936823494854443016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1076488969238724782) (lf 1071947978161651750) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 4362330137) (lf 109964249792584) (lf 4362330137) (lf 4362330137)) (node (lf 105015911276715) (lf 1080950780444147742) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777815) (lf 1044957720237375526) (lf 1777815) (lf 1777815)) (lf 2056427))))) (node (node (node (node (node (lf 90119) (lf 16443613405) (lf 90119) (lf 90119)) (node (lf 1946361873) (lf 116561319559252) (lf 1946361873) (lf 1946361873)) (node (lf 9224227824150620029098) (lf 7527055300772736909352) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826967) (lf 1004406082405629994) (lf 1826967) (lf 1826967))) (node (node (lf 92918464454791) (lf 3195173) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920940892388331929636) (lf 7379562399781945344016) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 35738356260913) (lf 954858786970566702) (lf 35738356260913) (lf 35738356260913)) (node (lf 876611) (lf 7674512142180183867400) (lf 876611) (lf 876611))) (node (node (lf 96217938927759) (lf 3440973) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218744414351) (lf 918817893310365720) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 918839885153534016) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 7674692289463813898254) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136283269) (lf 3408255) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573477) (lf 1080976068271767580) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843434573) (lf 1062972116733624328) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 7674692302657953431590) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1335443) (lf 8523620417) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 6862873421732043227152) (lf 1368227) (lf 1368227)) (node (lf 12685107381) (lf 837761896110571560) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 130856849883184) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454317793767399558) (lf 3359023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10994736874783047434250) (lf 79173293899792) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 46734412161093) (lf 864790092957876276) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 6936777487219280986120) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140973581) (lf 3408215) (lf 1140973581) (lf 1140973581)) (node (lf 35737416622097) (lf 864777994168942620) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679437) (lf 918844281589432392) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 846758097833033748) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546503) (lf 10939531292) (lf 10671546503) (lf 10671546503)) (node (lf 12819292339) (lf 6641584558137745408030) (lf 12819292339) (lf 12819292339)) (node (lf 132505178595533) (lf 1004393985898496014) (lf 132505178595533) (lf 132505178595533)) (node (lf 111225344864161882050265136) (lf 882808885621522480) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 79173293146128) (lf 15369412773) (lf 15369412773)) (node (lf 69823350956079) (lf 92367030583336) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826971) (lf 1071972722408276028) (lf 1826971) (lf 1826971))) (node (node (lf 13624500363) (lf 3408183) (lf 13624500363) (lf 13624500363)) (node (lf 15906349221) (lf 711652312061558808) (lf 15906349221) (lf 15906349221)) (node (lf 5302198343) (lf 837769592691966006) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 6936615359831718608908) (lf 16443613413) (lf 16443613413))) (node (node (lf 5436219409) (lf 3211625) (lf 5436219409) (lf 5436219409)) (node (lf 92487031301390908245950482) (lf 864786790262095900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323533) (lf 1080976069211586636) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 6936723459416915230756) (lf 16175177933) (lf 16175177933))) (node (node (lf 10671579283) (lf 107213658980392) (lf 10671579283) (lf 10671579283)) (node (lf 12282306713) (lf 6715425577628246376478) (lf 12282306713) (lf 12282306713)) (node (lf 1990867) (lf 1004400583371014164) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 8560145037491505184828) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 11208302727) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 6641611572038928285712) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691405487) (lf 7084387489496965791790) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810637) (lf 1099005867393450088) (lf 1810637) (lf 1810637))) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 7822230218754297856024) (lf 34637904994319) (lf 34637904994319)) (node (lf 57729796874249) (lf 864793391492759610) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 7010609501709550452748) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 100064014286876) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929432590) (lf 1004379691844468744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090831) (lf 8560136017098110894116) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 105014031999119) (lf 107214598504502) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576115755) (lf 864777998329970718) (lf 34638576115755) (lf 34638576115755)) (node (lf 778329) (lf 1071979317867429924) (lf 778329) (lf 778329)) (node (lf 8121147447) (lf 9003056047545201262654) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 548875) (lf 137455329968316) (lf 548875) (lf 548875)) (node (lf 6509797393) (lf 8456503331) (lf 6509797393) (lf 6509797393)) (node (lf 1548349) (lf 783718702192640040) (lf 1548349) (lf 1548349)) (node (lf 9076798002143725928598) (lf 1044957720505810986) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 84122371432581) (lf 3326245) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 918813495263854608) (lf 128104447402149) (lf 128104447402149)) (node (lf 532543) (lf 1080959576134516782) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 6936714436824497684488) (lf 1990885) (lf 1990885))) (node (node (lf 113810124955787) (lf 3440975) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384971407) (lf 954846692342661144) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 927847084810944576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 6125057704176870785044) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 954862087049461892) (lf 878288798419763216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16443220149) (lf 1080977167783411740) (lf 16443220149) (lf 16443220149)) (node (lf 44535523123217) (lf 1004384090159480844) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584210993) (lf 9002857875967457067046) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 872488965) (lf 7584096321) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 684626316250775568) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559221) (lf 864783493874843688) (lf 12953559221) (lf 12953559221)) (node (lf 1007699) (lf 1004410480989077554) (lf 1007699) (lf 1007699))) (node (node (lf 2885787659) (lf 3178801) (lf 2885787659) (lf 2885787659)) (node (lf 15772016811) (lf 810731499300290584) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943859833552900) (lf 918833286473154612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 7674692286165279014920) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854089) (lf 3359067) (lf 26939175854089) (lf 26939175854089)) (node (lf 11215908654132681310224) (lf 1080950779503951900) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 59928551661581) (lf 1080973869248675912) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 7010564470111323176980) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677893641) (lf 8053612572) (lf 1677893641) (lf 1677893641)) (node (lf 12819292327) (lf 756691605259616286) (lf 12819292327) (lf 12819292327)) (node (lf 132505178579145) (lf 950362884998135822) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 1071960072789655600) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11074183301) (lf 3178765) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 7084261372214724771856) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705591) (lf 92367433433128) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 1004410481794383934) (lf 2056395) (lf 2056395))) (node (node (lf 42333143965709) (lf 3522871) (lf 42333143965709) (lf 42333143965709)) (node (lf 129754989936804) (lf 8855193843688383250456) (lf 129754989936804) (lf 129754989936804)) (node (lf 13490512007) (lf 918834385984782390) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 6567707499954620760076) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697043081) (lf 3178861) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816485367955) (lf 95665565057052) (lf 102816485367955) (lf 102816485367955)) (node (lf 8707854109071898132676) (lf 113258154164302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941733) (lf 6936741473815424745508) (lf 1941733) (lf 1941733))) (node (node (lf 12550627467) (lf 95663954444323) (lf 12550627467) (lf 12550627467)) (node (lf 12953395353) (lf 6863008537417445982238) (lf 12953395353) (lf 12953395353)) (node (lf 64327135043605) (lf 1044957719029415956) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306044981) (lf 8560172059089269456956) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 8855220860888101011472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691307167) (lf 864786792409727022) (lf 106115691307167) (lf 106115691307167)) (node (lf 1040479) (lf 5460866824533992112136) (lf 1040479) (lf 1040479))) (node (node (lf 25840603766799) (lf 3227973) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 810731504266543128) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485861384) (lf 1080966172667281466) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 8707709956493916209164) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3309941) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299813) (lf 102262634922012) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405666967751) (lf 1004393985495842824) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 8560145024297365651492) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 999903581552427150) (lf 107214866989114) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 94905178124558541550600218) (lf 954849988864278558) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 679959) (lf 122606686961702) (lf 679959) (lf 679959)) (lf 135805928259766)))) (node (node (node (node (lf 1204357) (lf 134156258083004) (lf 1204357) (lf 1204357)) (node (lf 6510092313) (lf 131954482544752) (lf 6510092313) (lf 6510092313)) (node (lf 35738221977629) (lf 8855247895680004816936) (lf 35738221977629) (lf 35738221977629)) (node (lf 5973385241) (lf 116011093688368) (lf 5973385241) (lf 5973385241))) (node (node (lf 110512261111941) (lf 3326247) (lf 110512261111941) (lf 110512261111941)) (node (lf 11342749833) (lf 954842292282884112) (lf 11342749833) (lf 11342749833)) (node (lf 532529) (lf 819754096684089396) (lf 532529) (lf 532529)) (node (lf 1990887) (lf 6936723444023752441864) (lf 1990887) (lf 1990887))) (node (node (lf 6420178585566483398790) (lf 3244369) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 1080947481506611224) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 954868682575216704) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 7010501419716539875348) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691192343) (lf 810737553325326360) (lf 3691192343) (lf 3691192343)) (node (lf 134702859460773) (lf 116556688949276) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843418185) (lf 1004400582834143244) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 7231970447087142141994) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 2483134469) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 783705503086903312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356244535) (lf 918826689403387944) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 1004407183125233724) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9597722763) (lf 3326257) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 1080947480969052184) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 125908377247941) (lf 954862083492184116) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 9002857859474782650376) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140957193) (lf 3539291) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491159056) (lf 837761893560287260) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 100344827939109294114947084) (lf 8855365009061525962828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639370194860933196) (lf 8560136008302017871892) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10268893321) (lf 878307491057238046) (lf 10268893321) (lf 10268893321)) (node (lf 16577388711) (lf 6641611579735509680158) (lf 16577388711) (lf 16577388711)) (node (lf 1080978823360118984) (lf 1004417075643023374) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507124957392) (lf 1071984262045827120) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 711647914417700880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638307647519) (lf 8855247898978539700270) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810525) (lf 1071979319612260414) (lf 1810525) (lf 1810525))) (node (node (lf 9731940491) (lf 3506491) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 783709904489005080) (lf 1433647) (lf 1433647)) (node (lf 8486430125394151096454) (lf 100063611977782) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 6936723446222775697420) (lf 7047274535) (lf 7047274535))) (node (node (lf 114358941237384) (lf 3309933) (lf 114358941237384) (lf 114358941237384)) (node (lf 8929061901273753084066) (lf 98962489376796) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8707854107422429315212) (lf 116556689047636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 1044925280483147812) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 4093878293) (lf 95668451344430) (lf 4093878293) (lf 4093878293)) (node (lf 105565331456152) (lf 819742002056183838) (lf 105565331456152) (lf 105565331456152)) (node (lf 102762974708232082422267924) (lf 122606552743972) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662549) (lf 8707800054874742849596) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1122313) (lf 3490077) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 810727104206766096) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015642808479) (lf 918829989548884014) (lf 105015642808479) (lf 105015642808479)) (node (lf 794705) (lf 7674476113383164837896) (lf 794705) (lf 794705))) (node (node (lf 81604190059559036492267526) (lf 3162439) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026049810447) (lf 837753100017549336) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595147913) (lf 1080966173606936634) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 7010429358823966933006) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83417800140907063963435012) (lf 3424633) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716799950764785684) (lf 1080969471201902620) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8781650092566125297862) (lf 950362884595482632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 846767993437683750) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4362330141) (lf 107215269593152) (lf 4362330141) (lf 4362330141)) (node (lf 103916399648939) (lf 86869472444446) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827033) (lf 1004407181648838694) (lf 1827033) (lf 1827033)) (lf 8523833451)))) (node (node (node (node (lf 1204359) (lf 8523817057) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 5829855753602429288464) (lf 319523) (lf 319523)) (node (lf 1423171021246464028) (lf 819747497601056808) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 8120901705) (lf 122608700391472) (lf 8120901705) (lf 8120901705))) (node (node (lf 6198790635083801870468) (lf 3244331) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 79172891050000) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1614019) (lf 837768495193604148) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 7674611221371986198536) (lf 1925315) (lf 1925315))) (node (node (lf 7600842271574581174406) (lf 3473749) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1071961176664260750) (lf 783713199668314140) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980235) (lf 1080969471739166784) (lf 13758980235) (lf 13758980235)) (node (lf 7181262891) (lf 6936723450620822208532) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671562903) (lf 107212585287704) (lf 10671562903) (lf 10671562903)) (node (lf 11437260579116744491030) (lf 131949449314332) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 62128917192777) (lf 1044957718492545036) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584161873) (lf 8781496949281563050026) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 11342749829) (lf 918813493921284112) (lf 11342749829) (lf 11342749829)) (node (lf 35738356211759) (lf 8855364989270316662824) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056413) (lf 1044951124644003900) (lf 2056413) (lf 2056413))) (node (node (lf 10403045515) (lf 3424565) (lf 10403045515) (lf 10403045515)) (node (lf 12684976269) (lf 6641539518842936737816) (lf 12684976269) (lf 12684976269)) (node (lf 8412634141899923931268) (lf 1080962874669400116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 8707800026287440527368) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398541) (lf 3228003) (lf 44533509398541) (lf 44533509398541)) (node (lf 63225610018867) (lf 92367030124572) (lf 63225610018867) (lf 63225610018867)) (node (lf 130305886871749) (lf 1080976068271931468) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941739) (lf 9002866873271107174420) (lf 1941739) (lf 1941739))) (node (node (lf 972861642219094152) (lf 92369916264488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12282405033) (lf 7600842271570151194654) (lf 12282405033) (lf 12282405033)) (node (lf 1080978823225868432) (lf 1004392886789505044) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16577896691) (lf 9002857882564526833714) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617368583) (lf 3178773) (lf 2617368583) (lf 2617368583)) (node (lf 100616656707719) (lf 756683908678221840) (lf 100616656707719) (lf 100616656707719)) (node (lf 96111964126363120197550110) (lf 7084369475098456277038) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241820701) (lf 1062972121565462608) (lf 6241820701) (lf 6241820701))) (node (node (lf 112709673787525) (lf 3244349) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060971) (lf 6862999526919656341528) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259986953) (lf 7379562422871689527354) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 846753699786522636) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 3260783) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 837769590141796380) (lf 1482805) (lf 1482805)) (node (lf 61028197556295) (lf 131949449314400) (lf 61028197556295) (lf 61028197556295)) (node (lf 110621361578709332567834670) (lf 9002812838871671652388) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302559) (lf 107214464090164) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 837756400565698590) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003002018649834406084) (lf 1004407181514620964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443416757) (lf 8781695117560772362300) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 79790579942186610048679940) (lf 3440927) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 819734303461523472) (lf 26940786647049) (lf 26940786647049)) (node (lf 864796144299262110) (lf 927837188803641390) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 827459) (lf 7674485120582419595272) (lf 827459) (lf 827459))) (node (node (lf 113809185431691) (lf 3424585) (lf 113809185431691) (lf 113809185431691)) (node (lf 91276186993368266130636814) (lf 864774697781821464) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906181) (lf 900825486644019264) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404841) (lf 846754799298150414) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170901) (lf 1080973869248479260) (lf 12148170901) (lf 12148170901)) (node (lf 8781650092016033906830) (lf 950373879711924232) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 6936777503711955402790) (lf 1974385) (lf 1974385))) (node (node (lf 6509813785) (lf 112163273048140) (lf 6509813785) (lf 6509813785)) (node (lf 105015911211163) (lf 86869875294238) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728711) (lf 1062972118746890278) (lf 1728711) (lf 1728711)) (lf 2056379))))))
set_option maxRecDepth 524288 in
private def p31170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c3e0828b05320d5c74c8ebd07360e9c82d5067980e0aa4208827107b60d7c751822506aa0e6c1458299074e3a6475e905b9d721b5c3cb82e120b60cc2823c97d1121301e10f8e990516088474f82bd083b03546038ec285530d7c20e8ea3044a0aa4365824b058e0b2415e8017009e3abc73b8e9f1d0e0dc41b181db1d863aa43e083592086411c82042a986be10748318ebb093a089475f80d51d861acc82a8c071d3e419c125802d0096013c73b8e87015e14bc81385590551419e20e80d51d86301c74f90551d7e1acc1af90631d763a8c112868f0d8a3af43cb90671cee0b14757836506e23aa474390011fde253c821883111364102833c0af0a5e40941545063844a014c368824aa0ab03547618ebf0e323a7c603cebf06be3a8c11282b905763abc73b836506e23aa4743804f02c6092c34786c50da23fbc1ad8ebd1d76154c1d483a7055614bc74c8c071d71035675f835f1d460894367824b002e006c016804b00a6013c73b8ebb0aa63a1c297904501aa1c5438b87191d823a7c15c8eaf06c63aa43e0902f06b21a9c1fe82ab07521b7c75c8e991d7a301e13d82e1180d411675f8ea30efe1e5c7f88ebd107f1b7c38640d59d7e1ad4297849d0d9e1cd44a98957107220fc4778857095e172c0ba80d5015e3a7c15c8eaf06c6408c754441da0aa1074754827106be3a8c14582991d323af436b8241047e411415c82bd05763abc75f836306ca1aac3cb8e871d86419c831800b093a1a1c12a8ebb1122404441890698a4e253c39a50678d0a0cfc1299065912220c44a78732a0c73a8c14c8ebd1d7e1e5c757828b1d321b5c138906304a62244418904ea0c73a8c14c8ebd1d7e1e5c3558eaf05163a6436b8271073a3ae48278831112224f434487150e2e3b04830825500be39fa830c299044a030418582b708021762827c8af209d411614c8ebd05163a6436b9055083a3aa41388e9f207e410419f889d106a224c12a800b208a3afc3558942a08b0a2c74c82991d7a1b5c13890551d3e410444e8835112609540038001113620c475182c705923abc73b884f208a04f4069504591b622bc8228417019e0cba82fc77f209d41764048ebea0b722cc1299059907222524a1d0510e32229434488431285415e4048ec2a0ab107475488b505161c4a829c7351a0b149c29790111d7522d616b835f1d4608948298eb905160a6474c82e505c63b0473f872901820adc1fa8401048208fc15d8eaf06c60d947438ec3057a176673b8eaf1d7a3a8c6bf8d831d7e17643cb84911169176623481590f721dd408b86970dce01ac2ec87e0916b3afc3dc88130cce4044682852f1d75220e45a8961110517662ec85dd0c1e143c250806f0aea1ba426b50539d460b841458e98a0a31c6415248dd874e3ae220ec41d1d0e09c41af8ea3044a237474f828b053240fc74c87131d7a0e6c82086d71fde226c44e889f0f761f04418883510723b0c4578893127e1ab412a800b0d121c6475f82c71d5e1e84827c4910661410e74f8ea30e260b6c1dc8eb8a07f3a7c138904291bb10747438163009e0d7c112903f11ba0d5281fc2bd1d7e0ae47578163009e09c4751822507fa0ac475c8487207e1a84015805705160a6474c8ebd05c21b5c3cb8255209b0cc4825c89112fa22ba81fc163009e0d7c1128fef11bb0f1c0c4441d84e20d7c751903f1d3e0ae415e82bb1d5e3afc73b81db06e23b0c14582991d323af43cb904b07fa3ae41708487066222c441a88dd0839412e3e08eaf1d4608941ab83a707863ae42438b68a07f0a84751828b05321c4c75e903f1d7e1c643558797054a412644d8831129e400281fcea3058e0b247578e7703b640fc823c89b1062236c822c4930839410e14582991d321c4c75e86d704a6224c41a889d208340fc1528e770e320b2475f503f815e0a8a81ec893207725fc44e503982ba0d0a81bc1db015e1064151855911b540d624f80530da212fa819c49f00a61b442604865907e21922acc97d1135154e2ac863d0aa540c64b888eea05f1f041ad502d92a640ae4b88888a0531adc01d823aa04f213c47580d502ea12ba812c735113625f44a7487f8442017c177825490f7261443d411f8bea21fc4bc8928823b047400e811ea0471f041c387e0a0433a44757836d1d0d407e02d86d704a940760608723056d406e37587210ef924064b389008e273a6475182d91d3d1c46389868b0e213a4e13d82731d2540263399008a02f0c2480b501989fe13c430750178e521dda70ece1f1c3a183a80ac4811bbd1f0e30786550f861fba809c1c900552a5654a80f514dd145626684cf04dd143e28a85f90a1d404624f85dd0d9a130a807c7270e4a1952806c9811235244e6858417196514ce28c8532908b2114489500b8ffe0aac215840aa013132c2be50078ffe2052802c51b0a9d400e1e78bb28ef71ca415b47798ef61a543bc4407838610541f64405880e194c20250018e321cca7ffc1a5038e07c27fec31504dd1d36360870a8e7b1cf43a686a69ff71cfc3a786a69ff3072c0f54ff7867a0e8a7fac19702e606c27f9c1bf01320f42315c62b17ca346c0ff8b008c573fcc5fb81fd1625179e2e085e70c5617527f9c217040a2b1a7f8cec11d7e1e1c75140bd817202f432a42f584420bd41ef82a49fdf058c1ac4fed843a08da7f5c04901c9) (ReplayFast.packedGroup 6 0x217e12482991d7a3a8c760878b05163a642ec83db116a035415c82bd05763abc75f904f0f6639dc42f8ea907ba3ae41858e7f12d3054c0948a7890bf035412482991d7a3a8c3c589e10e2e1aac1ed828b1d32087c112885f090e32ac75c87bb074e0d5a42fc24905323af43558271204e3a8a2ecc5d91d520df442f8969057a413a4b4c2490bb23aa41be885f05323af47518ec10f16035415e82ab0f66326a42fc5d91d520df4124828b1d32217c5338968a0a73abc53ac4870835299e73f80d51d460aec1558e7702a604a453a496985762d6242fc37d04920a2c74c80d51d460894060830f0ef60aec1fe8e771d720b84427c159027a299a2ecc24905323af41458e990dae09c4112906f10be1764418889120b60af415d8b59209e213c837885f049209c41458e9905323af436b85d91062224482d82bd209e1ca415d8b5920a60e7475c840112d1413e751824905323af475f879705163a6406a8ec10f660b9462b4b599cee03547518e7f02a604a41718a6692d3092414c82bd0f7225a2430c86112e2237a4b4cea304920a6475e828b1d3241bc42f82bd1d7e1e5c15c82bb047e0904829839d1d72087c06a896920c23b0c3de834902b62054332818e92d339dc7578e8703b62d6242fc24905163a6410f80d507260e447618e870f7a05741a445d992d209241458e9920a60e7475c839b20de0a6475e821f04e203547518241047e0ae415e82bb047a3abc75f8e770f2e1aac42f8e87209e0b5c45a82e305ca100415882b31cfe3b042ec8ec30f7a0d243ea815b0b96063a829d06f04920a6475e828b1d321b5c10f827101aa3a8c1a29039068619f434287bd1d0e0024761804f04ae224415e82bb10623afc73b894f0f2e414a837c24904e20a2c74c82991d7a1b5c45c8831129e251475182bd05763afc73b87970d561bec26c87390a4e14bc81a8eba90bf236c42f815d03b600d40bb8419035a12141e9505b843e0b5c1298255073a017c75c830b1cfd25be395865490df25c44a94337a0960cda432c1331cfd20ee2e585cf1d76152624f853f8a9a130a1cbc6230bc50aa62a4853f0ca909261cb8eaf04923b0c1548017005a012c73b80531d76013c41d8e8690ab25f445c483b8b9e1ae40ed80d51d46089441d8421083e121c1ed8eb910aa205c0ae8ea906fa0e9c1aa4855844a1eec3de8ea906fa0e9c1ac483b8b9e237c47088391076218442a8179001a416a423c84710dd0aa61cb82490552203a40bc7d502f221944b742a9902e3a1c1cb8eaf04923b0c06a82250d96092c15e837d1d3e0aa4754822107c21ef40ae8349208222ec4b8889ea0ab1f54293905499571c5c36a87330d12253c4be893c902f08941c8906304961b143658ebd0a1e1ee440b4c1786263ae240bcebf1d461e5c1c880d51956305c37b8cbe901f203c31f8816a0db0c4473f506b8dca1c3282dc13d01a141562e585cf09863aea824c49f09854116039860e91e3127425787d511e225844b650438a4e0392813c733066223ae5aa8950872f0e2c1248ec31d46418c75d86b9072e1b143658ebd1d7e1e5c1628e7705723a7c154841d8e320884057852f08390e5e1248ec320c63aec35c849d044a092c15c82c5058e00b40278e9f055239dc75f8e87044202bc38c852f0b9e0a9c257889b12fa23aa124c249072e0ae4757502580da09aa603c85116ab25fc45848b585ae3a8c11282e505c63b0473f884f81821dea238c26704d2007434a82b6872f092415d86cf057a08942388e771d7e03540298245009e3aec2a98e870a5e076c5aa42498d9e0894124839705a6012c238c39304950e5e74f82491d7e1c643679045055208841cb82c520c639dc75d80af0a5e1ad420ed025054d092674f86cf044a0b1c757824907b60f847548387205e005c125424987260922154ce9f1d461c4c16e82a900da39fa124c2c91cee0b1c7578e9f04421b3c06a8ea3044a092c009804f1d0e0aa481b8249090a121c6098c011d7211c41e842a99d3e3a8c11282d70e260b7c13586eb1d8109261648e77058e3abc0278e8703b600b4057822101aa3a8c820903711360cac418884f01a10356112835f180e0aa41ed88b50492092c00b841d1d86035481782bd058e3aa474f83e11d5d10761af88b5044a0924125804f1d0e012c73b802d002e418c75d849d180e0aa41ed86b906d60dc47548eaf06aa0ae416390431d3e3afc82a80af0a5e0a9c2ac9026849322d460382a9044a1b2c20e8e9f049239dc1628eaf07c241ac7544249916a1b2c20e8e9f1d461b1475e8ebf0f2e1b3c761905504921aa4345835f20c63aec24e8c07044a00e4057852f0e6a253c4a988311072226c47782a7095e0b5c38985cb0b9e09ac743801f031d22d660382a91d46089445a8e9f20b63aa414582990e263af48358eaf058a0b1c73b8ebf015e1c64355879720920a9a835c3db06be0f7c75c83a706ae0d543e081631d860dc4743505b916a3a7c60382a9067a0f8475782c5058e39dc75f80af0e32341281ec4d90981341674f827105160a6474c87131d7a1b5c129903d054d22d611f8271180e0aa475182bd05720aec75f8eaf1cee416c7548363116a0d9419e8e871d860a2c14c8d051d323af436b82530d561e5c44b90678e72210e4218958a0b7301c154841104e20f6c1af8ea3044a419c0b18e8706e2)) (q (ReplayFast.packedGroup 6 0x17c7608e7f046e0a9c4438e9f12fe1ca418780c111620adc1fb8eaf090e0cc43bf877482b73a64751822b02b60d541ac87c11d86002c74886bb07b608741548e9f07fa0fdc75c8eaf090e0dbc4a182348553226c44882a505461a04003825484730f6c1fe8a751d7105e61ed800b1d2208748288e9f07fa0fdc8298eb882b7226c751822b00163a4410e80170052056c0b3816502c63a1c01d871513960d5c34787bb0f8e1f143e08ec30d760dcc11c8889111625c44b0895310c625b44f081791d5e0b0475f87d500163a4435d8d7f1b06172c2e78ebb0982130c80c85271d7a1e5c39a417980163a441b986bb02f23afc82a873682f3002c7488373007635fc6c182c31cee076c0bc85cb0b9e3aec15484c293c3002c748803b043a0dcc35d8239111625844b6889b1d463a7c15380af1cee2784167883b0fa927860058e91007608741b986bb047222244b889530596273675f879b2001272e1ed800b1d223a1c01d821d054a3a7c1fe83f71d723abc8108487046622244b888df03ae106238ac00b1d22058c743803b1136224474c8ea3043a19ec340825304aa001c02f8e7f0e2a0f6c4278e9f07fa0fdc75c8eaf2042121c11c8943911225c446f841a909f087415147158cf6002c74881631d0e00ec0b2816700463a8c115821d1b060d5c34786970f8a1f047618373047222244b888df0e2a3afc4a1829f1802304c46e8e9f0e3a3b0418b8eb9089a07ac5d347158e2a1c644278945856e3a7a4a1c00b1d220dcc38a8d7f1b06250c15b8e9f0e3a3b043d487770aea183c38590190c463aec2e78c529287002c748803b043a19ec11c888912e2237c6c188dd1d3e1c7476082a3062e3ae4226844f03d62f3246ec30b05863ae41608e771d5e076c2438420909f1c6438b8e9f061e3b0241cc00b1d2208741cd83a91d3209cc129483587020eac0b2835890631dfc38648018c46183a343c6bf0e190ab61568eba883b01cc13642ad80163a441b383691d0e3b0c124c051202108fe1af822700163a44757902106c20dbc7548ec307521f047f7400b84920a2c005400f854e003c34441cf92e2252206ac1cf039a00aa005cea3047e3abc248823f1d5e092413882ad1d3e3a6438982991d7a1b5c06a885f106222bc751832f06621e2c3cb8ec11d7e0b2473b884f0252002c73f83171d710b1e3d08330847f092413882ad1d3e3a6438982991d7a1b5c06a885f1062253c4a28ea3058e0b1475f8e770f2e1aac20e86fb0e6a3aec26c8527206903561568e9f0e3a3b0438c8ebf0d0e200474c824905323af436b8713044209c416382c91d5e39dc057884f00163ae418b8e7f00be21fc44988dd106a056c0b188331071002e124823f10020df474c82991d7a1b5c00582ad0e263a7c110827101aa3a8c11283df090e410481f9037113a0e6c743883502c63fbc44986a104aa015c015484f9cee20041be82ad0e2603544278ea290033a64754824904e20ab474f82210e260a6475e86d71002227441a889304a60e7475c887f1cfe226c41888af1d46272c18b8ec10f160cc41998491027a250a4e5c249047a08fc15687131d3e088474c827105323af436b8ea91002227441a889304aa015c003800b01aa08944f089cd1d5e00ac1f08c51039a299a400c2ad0e260ab474f8221208220041f080af12873abc1628e7690bf0884448889b04aa001c153485192fe214241cc011006a3a1a005ce990492217c15687130156002c7548801113e20e445d889d106a2574449889b1062251445789cb1d323a7c110824904e20354751825304aa21fc1cd839d001239fc75c810d05320c5c75e8ec10f161c743af8331090a11f41ed83490cfa208437c493f930a25ca400c2ad1d3e088482082a707c21c6475782c71d7d002e05582ad0e263a6474f8221049209c44a18b4300163afc1698719016e0a9c73f80bf913e416443f400b9686250c7578249047a09044e580ab004a008c00a82ad0e263a6474f822104e208946bf8d8311ba094c12a887f0736002c73f835506b2030c05f83db1002102c3dd87c10caa0a8c18b8ec3113e3b0441c871d127e1a2435c8ebb0552199426148dd849208f41568e9f044208944498835113a23725a1ce9910be09224a1c2490156008c15687131d3e08841638ebf0e320a9c44e88351126250c1cd8d0492870b1c75f8249047a0ab43898e991d3e09c4112835506b20f6c3dd87c11d861acc42f822104aa002c4a149cb8156008c15687131d323a7c110824901aa089411e89cb05323af436b8b4316b23abc1638ebf0e321aac1538d05113e0e6c41c8359127e1eec3444b599686092411e8023055a1c4c74f8221044a2d6446ed04107b60f7c46e835496b3092414c8ebd055a1c4c06a823d04e23a8c44d8831115e417c3d08c569687092411e80ab055a1c4c74f80d51d52278475783e118a2073c533c7ff0819278612482991d7a08f415687131d3e088413880d51d460b141638e771d7e1c643cb86ab054e226c41888af129e0ccc39a80cf168522d634e877490bf1b5c14c8ebc8bb30ba419842ad849209c4751822505160a6474c8ebd043e1b5c2ec83db116a217c39482b905763abc73b82ad056e0c341878eb91cfe121c02f812904aa22444be88af065d0ab615d89e104920a2c74c82ad01822d6242fc249047a217a4f0c23d0491) (ReplayFast.packedGroup 6 0x1aec11d888d0e1e24e426c901911e63aec24e85cf09590186751800b1d22003c1398e9904e20ea411582811d7a1b94136806d1cfe01c40398021003e09a416b821d1afe360c1ed806106b20d7c1bf83811d0e3b0c01d86bb01a23a7c11d82b5110a2224353897d12e21afc44d88df02f23afa068c21d01620a8c44f8971111208ea030c68f0f8a0d4430783d50c4e1c3a007cea30456002c748821d00c20ea406883db08060b5c0ed8e9f01f20f8c3e9826d1d5e0a4c1bd85cd07f63af41fb86a10f760d4c3e08ec308f222144be889b127a213c00780b11d820c5473f447980163a4410e8d7f1b0608d411b8373005a00fc01b8e8700563aec73b80bd0bb6063a1fbc00b1d220b5c115821d1fde11e47438ec100760c5411b8e7f110a02c44be889b05450f8e0058e910d2e1bac3728ec11d7a1ac423c40f987b635fc6c18013003e01cc038806d07c639fc3e287c106a2183c07c8ec283b73a8c03080d108060b5c184830507ee3b0475c8eaf03b61dfc7f8878b1d7a1afc149906a88070f6c1d4822b00163a4420183e304ce09bc14986eb1d7a3b04358878b08f23a7c1fb83fd1d5e3ae417481da88f308ac0058e91043a0b7c38e82a5113e25c44448235046e0d7c01d8fef1d0d0f8e1ed83a90456002c748801f00da0d6473f835f06f63abc1f18885110e22244be897f12e2226c45888df08f23a7c39bc2dd0e2702c4427447987fa3ae4173848702f20cbc75f8129058639da201c3db075208ac6bf8d830d2e0d4c3e287c106a209bc761801300e601c4036860f1cfe03e474f83f707fa100c11f8eb903e20b9c0f08bb681f3002c74886bb043a0b7405882a3113e25c4444823506e63a1c0dd818881a301841d48ea30456002c748821d0e26034439b8831056e3a7c41a86970f761f0413782691d86007c02b806d05261aec1aa8e7f1d7a0d7c1bd83c9016208d47578885110e25f44bf889b10b624f4458884f001e0f7c7608eb920be11e43bb81df0ab603e241ac22b07521c4c1ab835d06f6007c757826704de0a4c1e486eb1d7a3b043c581db08f63ae2418c22b0d2a1a74137801f06b91cde751806107521c4c11588dd106a007c036825b06aa0d7473f837b0d1e3abc1f1888512fa226c41d8e9f060a1cdc75c883103b52376751806107521c4c115800b1d22087434b86eb0dca0d5c7608ebd0e6e0d7c1bd878b0d623a7c11a8eaf03b6221475c897d0622226c73f883b81621c7a41acea300c20ea4389822b00163a4410e8d8304da0a4c75e86b10e6e3a7c3e98eaf06f60d5c1aa87bb0f82059c0b281631d863a1c01d837304662214443897d12fe226c49e88b1001e3b0418983151d7207c473f80b1109e0b1c21d8437178d003e38e86d5001d1f4e1d4822b07c622144be889b0e3e02c473f8ffd06223b0475c82f58e3a0bd239bcebd1d4601841d4871306120c1c1828ec11d721e2c39b81db1d5d1cde75e8ea31d821e2c73f822b00163a441bd835706aa1f040b18ec31d0e0b0415f83730f6625a473b41db87c6121c4438b55066103461d487130456002c748801d004602ac1aa835d06fe0dec34b8e871d5e09bc01d83e3110a22244be89711136214c38f8e9f060e02ec73f8e7703b6034238fc00b1d220874153884f0e3a0f7c60b8ec08e2708ac16b8713003a008c137869706b91c4e16b822b0e2609bc00f806d06ba39fc34e82dd12891c4e16b86950dd60adc76082df1d3d0186751822b1d32018416b82e30e260b941708e7f1d823ae4060872907fa0ada030ce990456002c748821d1afe360c030897d110a0f8c757837b0b9a08dc0168001000600fc01d80371d763a1c73b849f02c606240c781bb036a176c38f868f0f8e1f1405e860f0056133c03784bf0a8219541fc81d106aa0e9c0f7471f82c608ac0058e91043a3fbc1ad839b07b60fdc1288e9f112640ec15145cd80163a4435d8ec300163a4429fc6b720b9130e0b1818e87c7002c748821d081e056c76183810f820f8c75f86b7046a08dc810803f1d761b342ee87e087c708ac3e088350702002c748821d1afe360c3638239046608dc81086bd0d623fbc75d8ebd075a127c02885dd2032130211cc6c700163a44016803f007600dc75d8e871cee127c2ee853e82b7087435d836f0469018674c8ea3067608ac0058e91043a224444d84c302b60d7c1bf837b07023a1c7578ec3007608cc444897112a608e439b8e9f05520f941ef83e311ba002c748821d007608cc445896112da1aec6c08d7d10760a9c34086850e3e094c12a87d30faa01843f385cd074618dc4638981126120ee0058e910d76087400380af04aa39dc34186d70faa3af42e786bf1d76013441d48dd80163a4435d89cd1d451cde0058e91043a00ec119888912e2254c35d87370e521c8c41c473780163a4410e8ea31d5e00ec119888912e2237c42987371cee076c0688e7f01820adc46e82d48e6f002c748821d1d4600ec119888b12c225b4444897112a6221c4bf88b10d7602ec15b82c31d7e20e4186830f1d7239fc243805f065e095409186810d061cdc3ea85270b9e03940268eba90733afc7608ff10e2b1c5c39940d1815a04a4068423980163a4410e8ea31d0e00ec119888912e2237c74c83db055208e474f44c391362244115800b1d2208741cd8839074e094436986790d021b7475c8001000e))) (q (q (ReplayFast.packedGroup 6 0x20241a542c7891a0b1a1a5c45f1d32003c754800b1d220da476180f71d460d2c37282930d821c3447987b48697002c7488ebf0d6e003c75483691d860d9c74382391d46087475e82810f2e11844b888891176252411b802d000a00fc1a58ebb0d06127c36685dd207a1bea230cea31d7e3af43cb800b1d220a041188eb905ae22cc246833088bf003c75482311d720e740058e9106c23abc1b48ec31d460b5c246905d04e61adc3cd84f1066225c445940f79d4608c475c848b01ed100e751800b1d2209cc0078ea904623ae41ce823905ae087449e888512fa224445c825100120d0a1f3c855110908be445823a81ef08e475182311d720b5c0078ea900163a4410e80f71cfe08bc74c8315060e3b0474f871d054a22744bf88b1065e0cd413882810efe0f9a117c39d04e60cbc4598971045e13c21f3cebd1fe20ab63728686855308ec002834881ef3a8c16b800b1d2203dc197833504e209cc140877f1d323af4372879b0d0e3afa07bc2a904723a8c1188eb905ae002c74888b3115e25c44be888910b6239449e827104e60a0474c8ebd044e1b940f0846108be20641cd8ec104da0c2402b8e9f016203da154c23904623ae416b800f1d52002c74883691d86078415488af12fa226c472846108be20641ce8ec11d320c243898e9e85533a8c16b800b1d220cbc19a827104e60a043bf878f1d323af476086eb047f1b0438642399d4608c475c82d7001e3aa41f383dd1d3e3abc11c8309060e3b0473f823f1cee054c09482ad1fe20aa4242842d066a1ed445781e1103229e44be833d11ca118a154c2311d72003c75483e71d3e08e41848ec1060e08fc751800b1d2239dc73f8129055a3afc38b86b71fe20b5c1548341866a22c44bf89510e650aa60058e91046208e475c800f1d520f9c74f8307047e054c7518e771cfe04a4154827105023af437282ad1d7e1adc056803704520b5c10e843b087a0d0413683d100ae0d7c07b823b205621721a0cebf0dca39dc6bf8d83076a0edc1608ebb0aa614bc54942c18d86406438742ad9d72003c75483e71d3e0f741608eae855308c475c800f1d520f9c74f823f1cee002c748803707ba3abc10e82a9046e1adc1608ebe85533a8c1188eb9001e3aa41f38e9f04720c1c73f823f1cee04a418483dd1d5e0b5c443897f11620ccc1608ff0847f08c475c800f1d520f9c74f83dd057e3aba11cc2311d72003c75483e71d3e0f747578ea305ae002c748821d1d320e7413982391cfe0c3c76086dd04a622444be8885047e0afc73b423f80163a44139800f1d52087401b893d046e0da435b905d1d8508e6751800b1d223a64139800f1d5208c475c839d07ba3abc1f38e9f05ae087402f82511122224c4be897f110a20cc49e8341057e39dc01b80ad046e19fc008422f8cfa19e410e88951176094c1178344846308e41188e9e84730aa40058e91060a3a8c1398e9884630aa40058e91043a08c44b8889f1d4609cc74c8313062220ea118c23111762224154827100163a4410e8ea304e63a6418983111d8239fc41a88a511ce256441c800f1d52002c748821d04723b0c1b487bd0476001401b83491cee0f841658eae84730ebc0058e91043a08e411d835f047e12641e8423191760aa4138800f1d52002c748821d0cfa1aec1178ec304623a1c0ae834706920e6c1f08eaf09320e3c1e8423180163a4435d8ec30d6e3afc35e8ebb055208c433d82d7043a014480885270a9a39dc05782a7114624e442b80d31d460aa40058e9104e604a48368e988553003c754800b1d2208741548e99060a0c4c1888e9f1d8239fc38e8835113e22944b888e71112256449e836906c23b0c757853f001e3aa40058e91127a0da476183671d0e087411b802d007e08e475d8ebf1fe24044293873485530b5c0078ea900163a4410e82ad1d3e251475f86b70e32100c1af836706d23a1c76182a9067a13c44b8889f054e000c003823703b60942278c21d1112225411b800104a10aa60058e910d6e08746bf8d8320a20aa444f897d12e2221444a8237005a000401f803704aa094475d8e770da61b5c1cd849f0d9a1774808854b1d7a13040c88541031e13fc27881b502c21f0a4a2c969128a3aba4b4c00f1d52002c7488361080525160078ea900163a44201836920ad100e1568e9f00163a4449e8831110a39fc4be831708063b02156c00f1d520c3476086dd20b622444be894f110a3b040078ea900163a4410e893d06d20d847618eaf10123afc7f886b70e2e1cd411b8527007e0ab249ec00b1d2208741198235005a00fc01d80370d6e1aec75d8e871cee3afc761854d202123ce18a886491c32d5444348dd8dd61dd242fc0c50ca9100e38e840290773b0473f88358e3a0bdc05882a69063017c177821d1062095433c8681046a0f8c23c4831843a2244449897d12fe221444e82350cf611e23e9c11700d6183a3e2c96111c11eee1078ab08eef2b341078aaa8bb7082c52f45cd8dbe1dd223cc0b105de0a9a201c2f10dba217a1fdc07304d50fde24e852f095d0f8e2ac888486a308ac1c087c106b10ad649c88f283b7411c442417990321d7a07cc7810e2903463c08caa80c3133c015400f8456002c748821d1afe360c751800f04e209cc1408e991d7a0ea4372826d003e01c4030835506ba0d7c1bf83810d1e1f147438ec30076) (ReplayFast.packedGroup 6 0x19b42b24233843a08ca46cc8e911b1230e47488c2925b24ec49648f9927623e243bc93b10ed20de4b88836909725c442548ed92fe23b2443c97f110d24de4bf89509213259c484489992ce2262493c979124d24d64bc8976917f25e445f4929930224a2482c981120924ae4c2892a91a3261446848a7930a229a473c8e712c524ce473894c91eb239c47a484192722102426c9391099218e4b08862899325f4264493192fa256a472c97d11c91a264a086888c6f24dc31b492f926618da496c9350c6d24ae4978636925324c431b45f5925617d2493c9290be923e649685f491ef249c2fa44c991ee1322420c8f9099100464208010906f20dc0084257843e095a1d5c3810f8205941d58358909f188c331884e9b03067c0f544b38cca12ca53cc62714f120e61158838906b088441a4d7f844e40926bec229203934163679022995708ac8174515844e145264dc6eb202d1dee114877a8497089412544bb893e12ea260c49f09811f262e387c882d317240b4426d844e09b2137c22704dd09ae113826a84d3089c1344267844e099a2f2c5c30bc917862e185e08a4b128c29244bd893e12f225fc49f097d15e6339857889af128426b42b784520ada2bdc6730af515de33985768afb19cc2be457f8ce615fa1adc22b06b50d76115835c86b308ac1ac435584560d521abc22b06ad315e1158fee83df19d40f741e98cea07a20f5c67503d5314e33a8ffe98a306740df49cd8b3227320f8c67503e1305e266860e9827041c0e5847503db19d40f64bc78082027a5dbc077036112ce2e187db096523be370870e8e2719d4389486f8e6a21bc4774ba788be13a2488c9110fe52d6607d810100552d561278f7696871ff43fd86a691ff25e447f487991d221e253cc19f013606fa45dc9711175234e3a3880e87f70fec4694a758ff2113c20349e1833e19d4083815703d2021404781c72025216e33a84cb0b56216a4e6c6f700f6129c27748918c4a22424e5c0df0055174e2e085d2907b004449c883c91231f7c44845e38b8619942f14983813616d40ab496d837e068c1e8496b8c1606fa490c93b1241242e4c2890a92d31b7c3b9496588b224fa4afc5c10c2a05d43e8865f0ba9213e2e1884e8473170c11c49598dee187c03d84c70b1e13b24aac96712c9252633387471019177e333880c896712cc2ef43978b8619943ef8396855319d415449458cea3fe2448c5c30cca22424a1c667102524fe12783a49157259c4554187830e05fc015493d8fae1a9a492c63f0c821022201c675080524761c683d8923715c408e471f8c8218e438f4911a01a25d2479c08f010a00aa1f6c3ed119f231c464c98111a523162e084a70ba122f64c288c4917324fc46248a3930a24942fa45e38c4a178a450c98b113b259c488489b8fce3fda44ac4250935101e19e8406912306142f140bd817a00aa436c42510d9222633a84691ff12206329881090e725e4464486b92f221aa436c7ff102121964b8896a90bb0bdc7d7485b821215e242bc5c30bc5213e25885de9077170c2ef483982c60d52054c4cf0c1d029e0538013015120ce1a684088f8719d4236871f835207aa389c1c901f607a2356c8e9119d1a0e4c289828cff1ffc29fc6670e8e204a278c1cb0cea3fe420481a503520d62230c4ef08bf246c4c088fc883b25e448e440388e606a47fc43fb9302261a1a5c93b11010b1e4c088728553067c7fc4237807e08da11cc66309621782118c6ef0dda183a117c7290ee905e635687f10df103de11386ef0839003e11383d1076e183c37783fa801b08e475182d7001e3aa40058e91043a03dc16384031d3205e475e8281127a22144be889b117208bc1a4800d109e0d2a117c2c71d46002c74881791d7a0a0449e888912e2254c443897f116222144be895b1172226c2018e99047208c475c82d7001e3aa410e86850d060a9474f83091d821e2c3af8331088640e42308e8682f30b1c0058e91043a117c0bc86a90d8608ec01f8eba82f33a8c07b82c708be08c475c822f1d5e121c2018e9904720b5c0078ea900163a4410e81791d0e13c4154841b11b625f444d82a506950aa610e867b0d0a0aa2278cea301ee0b1c22f893d065a08bc75784031d320b5c0058e91043a22f44b089551142118433d823b000600dc38f8e771d3e0c241618ec10e2e3afa230c2c708063a6407b812304723a8c16b800b1d2208741528e9f060e39fc0948e77009202ec07282c30a4e3afc35b873482f33a8c07b82c708be24f419684031d320a4c372823904623ae416b800f1d52002c748821d00760574814823b1d7e19e433d867d069222f44b0870d12be1ea40bc8ec088bf0b1c1188eb91d4608bc75784870472250a1a5ce9f060e2192160c93b10d908be0078ea906963b0c3de800b1d221aec16384031d320a4c372822701ee08e4751846105261b940078ea900163a4410e8d7f1b060e6c1da83b7068a0b0445e8ebb12c200fc117434b858e100c74c82930dca1b0438682c708063a6407b8ea3027a04cc73b8e7f062a0b2c3da42c781ee3a8c22f8e99044e0d2c1cd82c70dca0a4c230c26d00da2192163c00f1d52002c74883611d5e08e475182311d720b5c10e8ebd05021ac416388b3115e25c44be8889113608dc0018037109e39dc15f8e9e8697003c754800b1d220d8475783691d86)) (q (ReplayFast.packedGroup 6 0x2ad21a5c44d033641fc0e288cd0696078a57ac46903d92bc60d28888919f2d8c5ce902f16d521ee1e18af517d20f3c4678ce9208207040f981f5162a2c2c5788a2b08b61f4432f895f02ea4264488819b12321bc4212887b0936078c2338ad701ea2c242d68eb98e921ee2674c1f316162bc457b86ad92be1ab483f4be983f2233a57ac8cf03f20f3c4678af383e62c4a467c43115e62bd4467820b17ed233e1e18af515e6233c24d4bd5840e2a7a57cc6670ea2204a467c43508d2233c1058cd6919f233c1058d62919f065c467820b19e12bce1e78af5211a40ec1e18af3158e429c21a849908de11a456c8b1b15f21fa453a87f9082a0cf446a88c91e4e0336439898707420b9440d4011819a004257ac3c3079e429c57a816f093210d426f903b090a09c45ea846917d21f4432f895f041624644919041117a230c423887912221bc475c8cc719e6065c4a6866f103a081c26d83a500ee33bc540909119d13ae60b781c3082a07747938379040e00dc3d086b112f12fa61058cd3214a33b25eac3c3079e429c57a8bd504162fba5eac3c3079e429c57a816f086a137c3e8865f12be246449188bd108e082c8208bd517f224440cb8eb90cde2074378820709b60e9403b8bf514a22fa4848c24d210716d414f815915f70b243dc4af595ea11a48484af5a1461f444af817515ea248c57d88c3210542a63e8895f02ea105419e88c092971bec041884d1295429e218849a90830ce435b8841116542960cb820b204a355a851cb0f103e2c2a850c5710b75427e05d909d8082039284dc5190ac929fe103820b14fd2bd6578881f15e9426684b8b19903e20a458c5097962a20745885095953a20745505093840e082c54b5091958a207c564508f8e92204a846d08d172a05cc55c508d82de05d45864985834e2612845c4691129422608381ec919f1fa419e88cea0f7198483d4b2388d2126a0cac197032a2c8a843c7e70fca2d9a842c46f020e07ba841c33d082a0dda276c66d098e13b2488c61512221752840c749101d41fe0cd907e8ba3197425385d0a0ff113444d507d8baa2306460837690a740ac429507b8a3224b283cc7090b6a143a83bc74905a941d6634881f18d906ae409880f0ff61f820afc15f035541ce34b87e098bb41cc62e845d08a62f3a62ecbb908aa3172839d06d089e116c5dd506d88ae112c22c8bde89bf186c83644db8b82136c48c8923201a228c42389750362137c3f950718e920b3a57dcaf7103e2bea4bdc0512091042e08581568bcf1fa457945318cba14644e687930a61136e2e085e70bae41c40d88867108e228c4bd84daa0e3137427288a312e61fca837c81d19dd41b630a8621161541ae32e85d489e7140c279860ea0c31b8c370860e8c3b2c3430e8d54a0bf1b3c3f050539622414c5fa505da03e2d0a5d3c65d0a6e2e9c2ea505b963207fc5fe505799b2207466a4cbf9982330c4118cbea03f1b0480f505597b62bdc0fd8a808d5b1ab4491505383f62a72660d0531052207c66050539972207465e503f8cea120a81ed03f2079414625385d2a09f1f943f38af4a0831f943f38cd8a07f40fc5638203162540fe10a81fb17ed40f65178a5503fe2a7a81dc3cf0792032a81cc5ad02b139363ff881305861032715c133067137a66f48e4d1bba0da47154de99bd238d41b78dd89bd30d941b08de8a06f119c490c2ab0815230649088c0a05f113c44d5029832e409619e844f0fd2233e53a88cf0745408e81d88b09d7f1f7440748f58ab20a9a0c8c7471d7d063633387470a9d032e0c880170319004606780cb095623d40085021818200aa80fc6bf101d407608a857e8e0f128c32a44db89b61fca380c7010e0e1a9a80cc8f5111d405e42b883b101a060c80ac6c9097d40463f387f2a00b072408781e89fff135c30745d18ba22e9c29c4ffd8cba14cc5d385d09ff324ac4814ff7899615da7fac73d168620327f8c51912553fbe3a385b30f713b0e02684bc92cb19442aa4111898e2592086c10d022200aa474c06d11d13b0608481569d7f169c8024ebd8da2412275dc4a50ba51186253865d08c2174a75cc19703613aa602684be9d233a444c54ea3a01a175274fc64f0aad3a6605080a9803e0622035c06b015113b62fa890109d93a4e35385210ece15da748c89d0ac93a1e011818889df13bc22fc45f0ba139fe80785730a49154628f85509cef131c2b1456191421582298c4a70ba614c45d3c909123d273632e84a7174e174a4c2c1a5005526060f481cb08f525fe36684be92fb146c2bb49799fda238419c49778a32158a4b8c1a502d121068158fec87cf0f9c1a3468990821a224b3c6c3097d259628c856092c7010c02385e080d301a430748f18d7223c24b0c6131399256e3f4896492a319d480a494d8c2e3fd211bc6bd046d11c6114847081f31aac07c4479843e11e21fbc6b507ed250613c8e929277088c81c493984fa407a110c22120a1094610f825091d3089c7fe434784460d1a1a2c22306890d2611183488687088c1a14255843e0952129c21f04a50a9e11082a68547088415142a584420a92255c49d095512b624e84ac895f127425745d78b82175a11ac21d046908ee10e823a8ac719b42b145d58b8217522e8c5c10ba1078e33881e2903719bc40d45698cda15a22b3c66d0acd158633685608acb) (ReplayFast.packedGroup 6 0x13c633287410fb62032089c11301be0f24467411389e2037a087c113021e00aa570c04d15bf02dc0724add81760392569c5b9157f1ee42b887b093bb013c2f24927809e014c2f0490f8b5e1d1c3dc40519076014442b48ff90261bfc3828b4280a301440c4462f85560b3a2b2c5b50e12144a1d1c60b034e15e4291802a8473188c11c41038c46144a06fc3c919760f3c57483a311fe29dc0488103195e037c2b2815882070f2404b89dd13be0e8c1e78ae911fe29dc5ab81f31796040c62a809119760f0c64a890f02b218bc2da8cc0921f0f241d183cf15d223fc06e8a76820711bc083908503da2afc081462f9952065c3f386210b022b4c659866d098e146406e815101ce158c48789270c5e32f422c8560957f17f43208999809201342f043a387920f3c57483c3192a32ec3f38621133223fc53b8abf086a2d5c0f98bcb08d211bc64c8c55197a1fe41d1815102aa02742c08ca90aca32bc2b08cb315a716b466045618eba131c28c8561103515962d98cc0874710d40cb89df13ba039c080810901f6079c0f28cb300561d7440d8989131621ac439889d07460cec0b4816b036201dc0ac85810aca159c28c84c7195e16c465445658b0215942b18759098e32e42da8ca8957f0f241e78ae913be27745ab81f3179621ee26e887a93330f241e78097197610c44cc8ae913be27745ab81f31796199406b8cc10e92203c40987db0ca62d0c37f87b9029626be4c281e893332ba453b88ff840e2d5a43dcb590391211e33285e0839313740f781ed034e404a081c4dd210a041c0d381ed02a20724048802a81fb03f4081802a810f0244043802a8ba302dc08d44bd8df606ae499888e812f0f241e78097108e2bb457481ab10522baa0d5c3c9079e025c4238aaf15d206ac1078a2483570f241e78097108e2abc57481ab15be109459181f9157d06ae1e483cf012e211c5578aed09be2b9c57483db03f22afc0d58ae310f626645698ae1094e26bc2ca88ff01222b9425e85ad1fd21ee43f887310ba126be4d788ff15ca16b47604ad38b6a3ae24d7c5810b0a055c0848ae493330324218874920ee1ec41698907052e0542483c10701f61dea47fc4a7098e19647fe8533120e23fc3f884e890f70f3c04b884707922bb45748ae707862b7426f8aaf03f22afc0d58ae30cb240ec378829d0e0a1c2457084bb0b2a129c43d85ad15ca265e26389cd09d223f44b8c90503aa14ca43dc1571e82041c0eb8ad31f9a112c24c8fe48357025c1e783c9108e26644cb86670e8e3fbc2d9829d0e0a05640ab81ab01b2037c080849909ba00aa423c097079221ec5ab8097079221ec1e78cbb09be32dc32f8171135e07cc5e58847130e1a0c8068ebb1721211e4d78097079221ec65b83c3192a065c65d87e70b820f3c26f884717222c2465e866f114625c4262846f0bae041c65481ed098e1944659876f0afd2e460b8865f123217542e982070f9629dc2eb8ca9094e32bc3338747129216cc327854e96130f2443d809718aa26bc65b81710cbe0f0c64a819719761f9c2e083cf09be40ec45e8cbd0cde2fa422c88a319660e8c1d284c506762c242348c9903861fe4495881b0a2e1d4c2bb85ad12e12c2679482d905c60b947918ef710363cf406087f50ef610945c84847996e05c432f8197094a174c48c8923117a211c0d8820700ee29dc5848107021231546598cbd17d31d7422c881b07461fd43fc833b193210942348b9183961022584c15702a2150c2da8ec2944f17f43058510935f0f2443d8097198232ea4b8c20714ed25362a7864f129121ee1e4809710f6233e1058b5a820b134c082857890f7025c278c3c9103e082c5ae4097812e429a264cac10406289a0b9c2031439025e04b84c910f605cc23484f103fe207c59944f189920f3c04b887b113505ce04b84f109920f3c26f887b078605cc44dc81f15751d6e34e87e08baf027483c4173886a207c5b387d10cb205cc2ea8919117a065c40f889b16e113c6264809710f6207c5cb44c9899221ec5ca44c9812e21ec81d83cf07920f0c138908d157213c45b28b6f03fe2cc419e86590c2219ac10a84c909ba0d54797844f174513760e381a503d5132619e8197135e170421a846f169e2e8c3f487f90746231c4668873201a0b0447c89890ba6253440d805d00661374041875b0eba132442444f1884a1ffc1e78ab907862d944d683c9042a29140ff8b31039611a427881ed0d2e1a745d1810702122d3c5c884db8efa11643ae8f3c812f21ec5cd887b17260f3c26f887b07861f445848173012e2d8c59681950fce19c40fd84db14822df404e8b9d08b6175c48c900d117a25d41d29011049a207437890831731175e04e906b0bae2e1425285b10a1e20743848b988caf4064255421b8b6a056204bc87b07862d8c58481730fa20f3c26f887b20760f243f3819704362dac4d489a7039622242348af10ffe10940f681a709e210242058b9d0f8203043378f3f0056136c22c8b7d1696025c0838e891e560504520421b87b62c240cb8173079e137c43d903b07920f0c138843104361f4432b85d5123222f4467421b934e26a419e83db19d23c9410d813d026605047678ef31d0202dc02080630056220e0e389708437077c242821b11062fa2674c3570f8e1f044084be9867a12147928339103a2e72584c3cf10f6)))) (q (q (q (ReplayFast.packedGroup 6 0x32046ef8b371b4a02c4565812318f12cde242871d05ae19cc33a80b70622374c36e8b3715960cbc0038d3699031d4c16b86730cea10d417a831f0636156405b806d115e0464091832e859708841658dd71bbe1d4c18d848b0526404a165c2211baa375c16583111b4a02c43c781331e5d0b2e1108dd70ea60b5c33986751ba60c7436e80b70596109c23e878f0736094c82388af06662cde091811900c605046b642cb9bae375433a8ddd05960f6c1f0847d074e3762165cdd50e3a0a942ac88af1bba124c3c783308443375433a8c811bae0b2c6f382211bba2cdc2438ddf20aa2542110c675084e11fc6ef82df0e3a2064246822085970b2c6f0c433059d3206242842d166f375433986751bae0b3c1658de70e3a0b7c59b811d1b4a02c45658c79826a37842a387af0b752cde16f871d0ce619d409180d715960cbc00380b11166369482c812100da374c16dc6dd04a908863398221024603845658c8d190231e405885851b4a052c6f042cb8ce61ea43bc42218ce619d408e8da505ba40ea07ac2471e46364411082cb01ea375c1e48dd50cea0b6c6ef895108fe109c59b42db85b6122c63942cb9c6a08841238f230cea0e146eb83bf1bca0b2c39882cf084e11f46ef848b17ce416e68e81f916f538d611086751c6a0f345da8c490406299271ac2471b223c8c110905b05ae06b46f18dd51bae38d41e582ca9c6b048c38c8797066622cc457884b0ab20a9c0018007016201fc71a8da4a0b70f3407a5055966e11fa81dc6730cea2f1464080f114e508861238f23044241541e59055078240ea82acde520760efc1c2503b8c8e191433a895109023174213840a98bb19d462e4de587920e12110c2471e4608841658cdf87920f2c1c242cb848e36446f28dd7059637747918cdf0926404a66fcdd71bba0b5c6ea8675077e0f34248903b0246038419788af0ab2337c6d280b105460f6c1ef847d1bbd337e6ee8de31baa191c32286030bee2b7c0a58d6d053e3784289831109ce102c6ef83df19bd40ee33a903b20aa04cc0a08da500c635b282ac6750ce640ec0998da5016e046281dca29149e07cc51e42219bc6375433a87312076377421684271bae1e5c110847d209f0efc1e08384844319d46ef82210886112421e8bcf077e2eaa110c2d70cea0cc44578559044211542278bad077e2f4281dc40f059d3c8e1238d9105860afc3228639102519e633c8681204d38d60a48d6c81f322c449b80f89b8f19cc39486eb0ef930ee33987290dbe1df207ac6730cea2ed46248c41182203d46d2811d01c2052c61d85851bc1365e1e48be6983b03043bd4a6188b6307252ec673187a162461b49698ce6297452f89690b221d2c5304b378c8e19141a6840c957b19cc33a8ba501e23022555c933112d296e031811892d319cc52f8a5d0b0a296a123c23d070a091c555823d12d212441e590129557381415d8d9492d3091c1c58d990576381a123c23d048e0e141e590130716125c70c438592d20e147918b3a92d319d44b48b1c870b07cc1c249698cea2ebc1058abc870b07e45664247854225a41f082470e3a08f459b849105be404c5558399070a38d46cb86b30f0e409a555c67506fa371c0eb8b3b163a07fc1e58aaa9e4707fc55542478542091c4b483e1166f0df470a4969881e08f43238645166e0df42064247847a12448098247026625a2123c491048e0ce4791823d12d2404a59bc675184e2eac0fc8b3692d3103c15086470c8a19d41be83bd079610344b483df07c238b42418dad062e38ca4b4c67512d13c8e457855905ba02c415382a30e320f841be8d96848f091c6d082c90f3639a2718c0b105ba2b2e791832e848f1dfc3cd87a1048d25a66138bab03fe2b2a123c23d048e25a441f8e6292d319cc164872112d2367a6cbcd97059238c2809c675185e2eb40fc8b388be707e459a43a18dd635fa1cfc6730cea0304036812083670e842f9839e82bf06cc0af4fe980623fb27f2c07300da15e27a1d02d0e693d060578f2e9e7f00dc7f64f3d89fa40d2797c71d05be0ccc791d023054d3bde02f8ef6980f301c0694ef78dae3bce17183331a6f412c12a4d2d8cf21a0439a4d2988de4222693c4c70b16158a56fc04102922b7a2cfcd2d1a52162c69b459b8b36167a692c5870b1a349a2cfc5910b3e3492696c5850b2a34b2767c76b09a215da760c4b70a9d130628086c3008e1302068c6ab01a13aee2d687b29d2b18940478183037d3a3615b80bb05a92bce02386c30a0212fa576d05b1ac12b26599820b15912b1e5638bf715e62e6a563caed1662082c56349919322270410789a29d171b24366880e96132c24140827b050a3a2a584cb09050609dc74a4b0996123a3275cc6cf07261f82744c01701c93a0602180a499d3199404b4ca984ee09ec7a94be98f521a1a5c8c5470b752936184826889934154264821503fe29321bcc7d106f12c9680f870c9187025c1ea437992be05d449188c306f128ee51d820316492d960fc820f14992d6654081f517b52c2613e8f4295df2d6c5b7833d16c92bb60fc81ff15712bae65d8cf1067a335a1f5c1c520fe11341f54ae78046063a572ca6d1696081c56b4ae38fa22442557c049031d0fae46388c907d523a637588e8919f1b843f745e7a09e179a089c20f155d037e06f83c9079e044c576881f15dd) (ReplayFast.packedGroup 6 0xccc041878700b236ea059c673016616ea17ac0310ce619d407081410666020c3c3805700b204646dd40058ce6001407085bd01671dfc0a08332800b19cc2dc83e50b6d000e1af80f504b610fc5e98247059e22ec0018885111a411c2ac8931056a213400283890d7a00fc05983e3097a138c17a854707d10bd633986751c1a38f438e883505ea0a9c6db8e510156001c16d83491bf512f645d86730cea12ac29383e9097a048c09781451b6e02dc08c805700da0b6c6fd44bd8666020c3c880071c1a1c7415343e98ce616dc28583e58efe048c19943e380ee19cc30185f709b2143428885470f5e16ec091814b065e020c02c84911b6102ce1c4803f0d7a1cc45e983e309b212f405943e391760f9425585370f220f8c2a380e107d114de1f288bb0ce60ccc091850b07d2163c2d08d4b0e9634d2285c6730a8e16e21f4c6730cea0fa21f2c8bb0ce619d429383e30666048c2dc83e507d338346c1871d106a0a9c6db80ab14b50f96339859d0b12166469543e3917619cc33a877f0f2216dc7068d830e3a20d41538db7015602d60a48a5a81670e2426c84ad0956170432e8527117619cc33483e30e3a20d415282a70156001c05a80b305b6142c3c88537120624ac1f483e51c6e36c46fa8d7906220524031811a8a1719a430185f70666227c2c0867d0a15227e29b8903121624ac3fc87630ebe1b6c2b1467d8ce616742c48a5d0e12352a1f1cd711c1e141c70687910666167414e8a5c87130e2438e8e0a800b000c1af804d0a9a1b2425f84d907c612f4002400386be08cc0018234800b22ec364804d0a9a12fc002871d110a156415380ab01ca048c19783330f2219f42488e408cfb2bcc27d8d8287c722ec1af84d9097a001438e80310cfa0f8c11940059c1e227c00244bd8d621e2c36a84bd046919f626c88bb06be00c4119888d111e2134499867d0d622fb63c58a618daa1bea45dc6730cea0b5c16f82e505d637ac6d4806d016e048233ec67d1c1e227e27d8e0d0f220514199467d89b2013415380ab000e020c09180e4871319cc33a8e0b1c760b7c41a82a705ea36d405580071c9e0b6c6fc834980da0c4409040059ae2140470740038d761ac435e867d0cf61aa41af802d00060014018803b14c20b7c153889f11762fb471d8dcd1cba0e2471783e106912fb62a684bf17da09247338af31b152fb66b585011b9d2f4e10e88b3115e40ac2ac8237046608d4001803100761aa433d86b10d761adc49d82c314c20b7c1534a619c16370c709854d0bba25ea49dcc811cc510fe12d80f51b320d7c49d843f046924ee49d8233087f221c458878f09260cc416b843e92771aec6d186b11b3e1af46cd80310076359c63c8d8e887f19cc33a833106720bac091811d1b1910661d784808547017c17d82da84b7096c07a824706be19cc33a8d951c32386c15182cf1c0a34dc442888f208e15644998419087e389c41a8dab016e048403680571bde0bc416d443f8ce619d416587210ef2406c3be8e230efe1eac6f786d30d621bec710883109ce36ac6b981490239106620c8e2706260c5c6f788311b55106616b871d106a0a9c6d5800706220b6c6f742a384b6386c6ca80f506be0b0c71286b7046a221482382a305ae0c2c182830d1b5637bc71383dd80be0b6a1a6c3bf09010a8e1af8e250d6e08d444288551c3619d41a68485090211fc1cd82a2869b0d7c71286b7046a222c3e28e1b1c320d341aec3db08350d3633a847f077a40fa176c7830e650a8e1ed83fd1c2a24ec1a28dc50f7a0e54714425b81ea0d7c32386450cea10d412d83db08161024155834d1b2a38641618e250d6e08d444587c505da0a8c6018c65177211241e48c5e854738641af835d08b611041518c8c86bb19d45e28ba508860f245de42ed8cea0bb422c8457087e0d72176c35f0cea0bb45d48bd7088e0f245e842ed88ba111466c82a383f21062130c44d18d9096e15180f506be191431c8d951c320b0c71286b7046a221482382ed04b637bc130839d1c2a0e0440a435d9b2e2ed2130c2d704a6094436e805f1c4e0c3c6d5425b9c320d7c1618e250d6e08d4442904705da0b5c4478843126219cc33a8309060e389c6d5825b04c209641ae83dd14c22fb42278bd294c319cc22a844d19a10f760f0867507ba2f5c21b8d9687bb1c5c3aa873286bb19d40f08bdf179e110c1e48bd884c319d4130835d03c22eaa1aece1907ba0ea470a42618e2e19d41368a610da61b9471187810ebe113c22a8ba884b738643228639003e098412d8a6107ba38541ae87c11029298633a8bab14c230aa176c0bb056e1dec34a869d1c4e0bb46f7839f1b560bf46028d91003e097c1ae8c5d1c2a0f746364d91877e09ba176c6730cea1b7417c825500ae017c0908daa854703d4123835f0ce6365470c82cf1c0a0f7c69b8885111e411c2ac893305ea389c16587211c461ac4151877920361df43bf8def0da61be4176907485470b5c15282a30d02001c05882551b560c546f74d37843a180c30286070bee08dc119815b1c3a00ec714854d04923712602c675180a304422a8ba4984b30945d58449185532066c38dd11cd6396c63cc5dd09812cde02f8254844340ac11a40f5848e364479180f50442379c6f082cb8dbe19cc39087a90ee5088611082d71baa19cc38e82cb090a10b46ee82cf1bae)) (q (ReplayFast.packedGroup 6 0x2cc16b80770ce619d411a87291b8e1de43be8c3b0efe1b4c14f8339090a0944176848107360bd402d825685db124c71b42a589ce1bea128c675088e11145da423584b6000c002835f01ea00c41198885208e221c45882470ab2223442680090586392473484910f360ce2059c141016500260188077043a0b3c1668009046a0d1412882cb053e0a94176812f1b7224e46d342ed8e420b2c339832f06661dfc3b986d305da24e417a42a5859601dc33986030bee0d2419783330efe0a94070814b0a260d342cd8d2518790d362488e3c854b25a415243498ce619d40918145023a0c5c152877f0f560cc472884871c790a9633a8673016e046402b87210ee61b4c12a8dfb0a8e4282128c6730cea3924700805b04a209541cd8681054a0f6c1ef8e5708fa12141978331024605143bf8348868b19cc33a8345016e01b408c812102460c54188832f1c92121c72b43458cea0d147248dbd025e1cdc19783db07c20f7c2428e331cae0ee423e43458ce61c8437587730efe1eac199812f028a36da11ac6731c0e38441658e0f127237ac80d8313062a38246d48487025e0cba004c0770ce619d416b8235016e048408e805700da048c03f81ad068a0b640048e10868b3804004c2cb053e0e12002c00304b603d4123835f0ce619d400282cf059a002416b8235016e02d40908d7100da0b646b7423585ae19cc110901b046a36a416c8da6846b0b741718dea8443384416e8dbc801300247088e491b1202d46de80b1046a048c248832f159622cc33d8220846b02d46de88311c0201043398675068a39943588235110a221c2ac88b10e6e0f6c1f083df1c66395c1dc847d090a0cc43bf87a306932e44730434580ce0a5405185071cc204d44b440b58ce619d405a40098ce619d416583451c1e361400480b51b7100261658e410ce620c46fe901b0626002472988af07be156439b43458ce61ac411a8885110e156445883451ae235e41a48d6910621cdc6b783df20360c4c6bd43498ce60d243bf87a30ef200342a3814b21410d26339867506620ccc24381231af60c5c08e43458d6208d444388b10ce619d4004834d068a02d605b80b4868b1ac411a888711620d241a28330869b19cc2a387ab029e16ea1a4c6b1046a221c45883e306660d163d18e0d1b6e20c46fd40098e4219cc80d83150dd61dcc3bf87ab06620f8c19940058006096c07a835f000a0b0c6d08d670596367c3588235110a411c004815b82b6364c1a1c3091b8d056e33986750dae095402b805f1b1a03041878120801319cc33a82d72036364c1718d8d01820d22002c00304b603d4123835f0ce60b5405d815b110a222c4478887208e21543e28843126622c400282d7069a00246c48e69071236f417182e71c02395c1a18e2b0efe1e5c3ce8e651cc2141c0a785bc868719d4242841880130b5c05d86730cea1de46e3877f001235bc1718d69023a048c248833880130b5c3bd83db0e5219cc3be86d30ef21dfc6e38c3b06be0e240048da71bfe0b9c35b8df707fa37c41a183450d0a1cca1a1c2d70cea0e6c2408485083500261ed82d706be0b8c1708dbb1b6636e435b83fd0df636b426c83e504ae00241a143e58cea0e6c240848507920f2c19c8123014d0e26339867506910d3616b86730cea39246bc8dc71bea0b8c6d8834980c604820adc23502b61adc7224005800a048c059c32f06661244059400586be19cc00283310efe02cc0ad8885208e0d246c48e690f2e1e747328e610a0e16f21a4c77f0ce61ca43bc8c9b0ee60c3c36986df05da1e5c6dd8b371bfd0bb66fe8b371b7102ce3bf86731c8a39243cb87290ee61b7c720400586be19cc33a8485091600142488e451c9238dc35b87291b8e1df424082351bea1b4c1cd8885208e094a002c48b092239241868e368007096c07a835f0ce619d421f8bd300060b0c05d800505da02cc1c483310692047408c830b00c635ec2438d7886930d7c07a825b087e2f4c00182c3000a0bb4059838906620d24155834d09160f941f443898f0e0e246c343e99bea0c1471b43e587d21244099832e869b0f941a681db02b502ce09180b306661e1c6c343e99b76369c3c383050662121c6d9434d8ea619d412686dd0546094c1908dbb07361e1c23e848506610d2607a825b087e0d7c5e9800305860014176834d01660e241a4833109220f920adc21d046e08cc11a815b00761ac435b893a87cb39146d886b70546076c11a43e3892236c409a8e3c8167048c0a780b306650d2612d835f01ea10fc5e98003058600141768349069b19d46b48d791b0e1e1c1988333090a121c55e834d1af50d2607a825b087e0d7c5e9800305860014176838906620d2419943898ce61dfc3c3878b016616f42838e628693096c00181331b62121c1a442ed81760d7c16b82e505d60ba41a482ed1ad236ec02087870d6e1c5c19c82350246223c42190430e690bb63398675023a0e7c0a48d6e800b0b0c1af8bd30ce619d400282d705ca0bac174834905da0474091814b01660ce2176c0310466223c4218dbb0d6e1c5c17643498cea12141a48da7083236ca1a4c39f05eb12446fa400585860d7c5e986730cea001405983310666048c09781451b6e38f408e848706163942059c7910f0e397a002c35f006208cc446884d01760b0c5e9800509b20bd405981230296) (ReplayFast.packedGroup 6 0x7fc558443f83e607e457f42658d320994015442d9bae35cc1418e228817191c322843301660aac206838104c11026372826c8773019c031831c87170a047204263886602cc3238645086a2484219843f071610d41dc843301661814303826107260e043ee87d90776089c13186a71ff60abc16743e78cea2f8c59383e384162b0a1dcc67513d227ec22a89b6871719d41f1838b065e08d611a8be687170f8c33a8bd1199a0d3622a8cc4868f1b94033826c85971c6415340b3816610b4213800306be0e2c1c6837b071e0b2c1a38675069a151c5e0434d83ee19ea1a3c675168e31bc0fc8bbc859719d423f82cb07360ba46ef8e591b9638b435d803b0f7a05741f3823a85d319d400282e908ba114c5ec42e98cea2f9c2288ce6859719d423f82cb20da31740028ccc859709c46ef8e591b9638b435d803b0f7a057411d888510aa0d1c1278df70f16099c2388e5700da382417b8db2816702cc1c982618c8a18e440840f58cea2cbc55b81ff173102ce07a8003059602cc25e8261077a0f041748273069a124433a850a85d3000c07a8261077a02cc34284bd059638041748491071331bc639881f18e1098600180f5016612f41658675081609cc7008389090237dc2438260871303d400180b3081609cc16583b91c010ba617582df1b4e0e246f5426186be191c3228df705d209841ed840908360e041bf88df1c06370481586bb007608ea205c00301ea02cc25e82cb1bce374c20583b987960ee2205c6750902102c4a843b98f1e0e7c3d140b384e202cc13482670dca019c1dc8de307bf0a146b643b984e20a0413f848a816709c41de83af0a6e02cc6ef828104fe394c22c8d7a81eb19a400186470c8a19d470c84950902386c1ef80b308120df41658e2701ea17dc1dc867c892b0f043348e190ce6191433a8639073e20443bc83951c4e37143d184950c56075c40e8b7a816719d400285bd016619f2334c6690ce6389c1cf87788f171bac1344669873e0d7c0018271077a0f2c33488311b561e2c6f786450c721e8c3c68e21029a35cc13a88110726375a419cc93192220a464648318cd238640738485093640fc1ed841b11b6156441a8e050f461e243c1878d1c46389471087110586141c0a847a38cea2bb43d1875d1912207c64747a38ce6352c40f8d508cd319cc33a811d1b5619a417d8def04d2099c37280671c4635cc3c4812d152a294a334c6730cea19a23cbc71d05e223d21c4c0c107111e4603682668f1709c43c8878b1b551e4613887910f2e36e437283bd04d11e5e13882851ad20ef4244479184e21e2e03683bd04cd102e24382e10cf90f7e70d86470c8a381420583df0b7b1e2c002c0050b791e2e33a867d17b2117467347378d0a37bc6b982751bad1a16342827304f235b2342cd6f04fe374a33ec67518e60bd429b85f68cf708145a54669a07619a43aa8a6b177e080c63d46698ce619d45378bc301e231f230cc7170e6917de2fb8bbd08862ee22fbc44908b6317a2dec6750b7a31b42248bba8b7b19d421d843d1789098633a8c5d178a0984632454784222c7a29bc6470c8a20ca285cbbd18de07fc56a44bd9bba38641398df48927019c135448b84d2099c37280671b0912260338266844322ec110445980ce1116372826a85970b2c1678c3b1b8e0fa2165c6730596406c1f4c3e9088a374c1408dfc888b09ec1398de287d3375c71182771bdd0efe36f826a873f191431c908e869319cc1a48c110ce60d243ac8c40869b374c1728de686931d5c3aa8c08868b19cc6268c0d0eba30fa001ccdf0005056e33a834502b62e9422d8c02868b19d45da8c1108ae308a0adc45d08b22ea2001c433000603241a683e90692056c166834505560efa1a2c349068a0d342198003019219d416682ab073e0e9c23e439f873e0fa21a4c3450866000c064834d059a0d241f4839f087f12242458e18869319d41fe847e82b70d241f440f581ea0ba40ad40f581ea386a1a2c34507d1106630c8cfa87d3404c1f4841916ea07fc1e68ab0883307e40f983cd15fd0fa633a8b2717c6082c1e68ac2870b08441068a5086bb2cb410c8a32840308040fb820514810d162198345209e0e121a4c67506920d721a2c6470c8a10241768345077f0efc1f1c67507c60f962248443087a2f3a1f1c67507c6332421d8bd687c719d421b844117bd0ee65e2844118c90e7e21982ed85da386a1c2c6470c8a19d423e8481055610321a6c23d202619d411e834d06bb2c741088bae869b08f41a4c1f7040a2cea1a2c675184a19d41a28bad08aa30d21a2c675087610f45da432f88b6113c5ec42f58cea319c5de845518e50a965f2825b83f2346a128c307073d091e02d82da846b1134673415b85ae0bf417c8dab073e37ba07ac2d705d60b946d9839f1bed02ce228845317cd00261078be2800710cc00140058cea111c222843917bd000e07a824706be19cc12d8003000a00c41198885111a223c44390470ab2213449988b1001202cc16a8da10e460b2c6cf86b102b60b5c3bc877d0efe1eac36982a51b3902ce12380f504b6000c002835f006208cc44290470ab2223442688871162002444587c50ce619d416180bb01660b5c11a8123064e04bc08e8dbd1b620d743bd423584b6000c002835f01ea00c41198885208e221c45882470ab2223442680090586))) (q (q (ReplayFast.packedGroup 6 0x91e13c8246993716c464d438f92920e3c29f4d739a2207e45b94d718e960b526b7c6c30e1935b60ee80c9043513ae263858309d535ae036826c927f2b2c01544578336115c49f46c78d921b1c41d4d698b6a144a6b3c09902b134de031802a9a4f16d42864d258b66056267dc2ab05992af60e68abc99bf021456a815499a316cc2a94cc98b660552662c06d022d12d625a89631332249c02a41118b06044248ac753122907f610281fc8bff17fc32a4c9b81c205621bbc8bf06ed32062da87b8922b426c43c891483fb07f455a445b8b0a25da1a6c45b069931f60d08538982f1fb460b44cb899616ac4fd4c798dee33f23eec7dd0fb21a9a639c72d0a49018625080608e171afc3854c678a3213a2279c4f30e1d317e2d59008887710ec670844919e510ee21d84551a39317614b81590ae20542628c04b17813106118826c966f1a6435087ef166d30fe34886990e15227e34c84a10d3e128c44f459980f6166437b8460987b1a4c34d870c98771a2c4bd4c2b80c6045a10dc09b043530960298ebc98471c8c15b44bb9d1612ea606c3911813013c1254c058a0e1c42085c5ab0215300e1858d7c97d3058c1ad4bdda0c21a1a5ebc26704d201c4118462d818e0ada29cc4cf100114d629a862d0a71259e27d896697a71b2c125408d899e02342884bcf80c6027a5e2c75d01e6426a5e1d0630a1d2f06367824a977f16b42bd4bbd859e1ff47464bbb8ce6132c40044a5894a175a5dcc5490a1d2eb603380a2975315ec2bf84cb0b7d1d6e346875a931b258c0df4441888210ec66443e587ca26345ef4b918026005408b4b6786b60eea59bc4a10b8a183a58fc9a1040a26a256ac0d701ba00aa565c62502fa31421aec20106b92b0e26985b6957b0d3c5374a958d1a1a543874a6f833a05a252ec1a100e9296e7658e6f04f23b32529cfa71f62173c7934a4d9f4e3ea42948fac943f3f247e185291f8925ae2fc896a91b7133c03a48618136236c430498d887626324fdc5130a1a1b0c82449e980c6010405144e98b821974494445f88be13a24e6c1a1011606fa4e0c475128910de21e843716cd26de0d4847703dd268e32881e8932b1974828498d886e10f45eb42138426085c520496984f63bda1f5c33d07d51186309846092a3184c4e6443f8c4240421a4c1f7087d09961138264865f110c197434586920d1217ac2e905e9167e2cd859e8b2316446924941834a07a230ec4df0c3924ee211903685d30b5c17449398dbe2fa2490c6eb1499057e032815e846f087411b43f780720fda444c19f111112ce31184b29003170c40040c38caa030c73f4903839607a247ac5191a4d236e34c86910e1e1e8c386489f8eea15fa431c653102518a6314860e8bef17dc42a889f0132218c348869901361c3c00d86a10b8a128401083cb04960f140de81b704da0fa43f7860e917718144d5489f8bee0f3c42a85f700361a64348802110c6227c1e5824b0f461c3c33d83c504d91e8e2da87a2913f218c2fb801b0d321a44010870d078a09b41e5888b849619ee584867b12823d2c13f8e9a90c727040fc89a290c3127c25086270a21215642a81f903ea264a42ac9a9040626322fbc5f703fe07e44ca418d8b6606321ffc3ff0ca920ce43c81dc90633a3416747c58ffe204a3d7c5a7031b127c251818c8f47127c250809b0c4e1432342c685105a1aee4138a1a8d0b27dc40f89fa8cfb1d24219880e8cf72c247528f5704ea3dea334c1f9137918ae0fc89b08c0b181435385231046286a302c6a70a4628322fbc99b03e626a2291c829103a285207fc0ff0a4615e22dec7530de21ec217bc6df0e4a1a9a110c2211c0a389c17b8daa8a93013436485488a8f1db43b486a68a6f19cc5c8450b80260054090449590661244645881d1911124640f8823191d122e50f820f155105ce0fc81ff02e5121e691875d1a1908ae1158229081911c639786a688b3017c779442d843e24e2210c067013d0e061c0842c881708241088ac487cf0ebc1f1c6e504d10f7e360870e868f0a541a34261911a213403f4177810603d6426888c8167080c5ba4003886605dc24d800304c20e4c07a83df0d0a09c40bb83bd07021b94136806d003a004c360870d086602cc18282cf059a1d2c3d7815701c90f7e130839301ea10cc00182711ae6375c21682750d8237bc372839f0e190e2e182849a87030e046c2827f1bc50986219826087030a041ef40f58c8a10cc31c80f5102108ee375826c81eb05dc1de8433000609c41c980f51c3212f46ee8347071503d60018177077a0e4c1ca823b0702075c07a438184e236fc13982811b820d1c6e740f582ee0f2c33a8ac708660e041cf80f4870320744148b9c84770e541c0839302ee0f2c21980030cea375c70a8dc502ba075c563839f047603d43798e2287af141c05142ed83f22f72131c3e317c505de2198177072a09820bbc43304c20e4c22c840b04c610cc001827102ee0f5c1f3849105da0ebc25e417787020e4c219835f0cea06b41e0847d1c6e372c6ef8e2d03ae057401d849102ee2184210445d96ea2de440f8b7a88b3102c1318433000619d470c8e1b08fa0ebc1d38def1c2a09841c9839507d2375c6e2827502ba35cc11dc1d700760d7c33a87df0982387c35e823b1116218c3e281770842085c0fe8b2c87cf0f9c21f845196ea) (ReplayFast.packedGroup 6 0x126a132c0f704da1b942884027804e1d3c13244cd81823682132c265099a320430188231746191e4148603973e0d1640f8ba084cb1334013868d0d16026c31380fd037e0f141e588610032063c00f826d0c060d143a78c810862203c6de867b189e208c1324345813603f400c88610c4e06fc1e580270d1a13340c786030d160f1400f826d0e9e20a464081f9176219ec6de83448c070584578887b03d2180c24c8c0302962ee2301c16100462bc443d908503d2126460182b702962f0c16744cd804e1afc36083458862203a013c3cb0136189c0df80fd193625ec1258027099a144437286fd068a180c83087370441180e2e4818e868b1b941e5818f0b92418433a87370689009e21880268a27066c812450f9896208c6274027878a0f2c04d8627037e03f40c7801f04da058c0b085c90046092c64d897b004e144c16787490e1a23a428745138796026c64d8627037e03f44bd818f004617240b08163004e0f1400f826d0496132c16185130b6a260c3da849b0e5217ce18b877c8a27026c64d8627037e03f44bd870d0cf6143e287814b03d208841a2c265105207e4801426583f22ec2110cb3f10522cf2013c24b0136326c31380fd0996218400c821b05aa368438687230a22149435386090c061fec3e488070ca9006607e809b1936189c349869b0032009c1e790490796056c0c781be82b7026c313860b144e349c38640fd82b603f41148225086241c20adc09b01fa0f3c0ad8225044e1a6c34989bf0e1a19ea0adc0fd044a089c34d869301360f3c386867b138a20a44e140fd81fa0f3c43040f581ea08da07ec09b1596170c64d862717ba037406b8ad500c20bd40d08185079e0f14656843109661994456824901fa32c440a8749058609942f9815b00da08820adc66503420f141e782f5030a026c56585c30c4e236c474814b0a261a1c49c869720c20d64323834502b6393481f8e568be7297447485f3174929765eb82690d2e1b941ac83811bd23002132c0d70c4e026c17a818501ba06841e78cad0862199464d84b3115a092440a8749078a170c52e8265181613ec474838117ad20561678815200e1ff415b4a5d85ea026c64d83cf096622b412484310c4e061406e8cad078a170c3a482c304ca052c52e822197ae1e2c110426585ea06140d0809b1596170c31381570a2601b434388e90d2e418460a83591bd103f6218809b15aa037406b806101fa29741328b4310212ed65da8b3e996319d40808bd714b932b6831824b0d8a144264fc0c1056d325e65c834b19dd2f7604d815104362b2c31384b30cca360c07e889108622b2c2e183cf04960b541668d7d0182222401581a100da23a44838b3f20062ed60fc8c46920f241c624881d1889241e483881f1769241e40f81f9168123a639b8bdd0cf522b604d86270a1a14442da814b0e1a1b9452e48a997a60b4a422c6150c3632da2f8c20f14f50f8602283038d8a092a17fd0a7198211bc21a88e901ce0f1444482ff0ea60c0c65e8c9718b61f9c1f08907060222b44548677108a21cc7bc8571196a159c2f883a4920f093c06f8c1a87c322242378c5b01be126460d832314fa1d24483880f05a60b3c06e8dbc86071f9440f8c99192a31543fc881b131622ac1f08303054210c43a4880f05a60b3c06f88f5809636f21f0c24f01be305217fccc108de10d447483c51112067c33a80df09320bfc40f8c9518aa305412783e11efa37b43ae8cb30e92203c3d887b5203e16a4387869720c218943f043e1864629dc084874919662d5c3da875d02963e340ec8eda85ff33040738cbd192e306c64f8c5b0c361f9c1278749101e1ec43da87cb0de21fcc4b988a7117a242c0d982ff064629f408485b30b6a32d465888f519590bfe7bb83e105fd23a61e28cc101be23a26e0c5c90b86063a474c06d11d2067c33a826d04ce1b948428311022a1edc3d881eb0c9a08c431387470b7126363128183131936fe3e08356889b067c38981e902ae071c47941e3838a066c22681e2927b1994278893d101930261cc8c088f2b1aac36b84e70f2a1bea601cdbf05aa300c1664dbf809e2f4c12582d30d1a030418582b6896b188c25a44d38aee15ec26981169b7b0e4c5e04dbb85023cfa6dcc52f1b6f02b40694db580be0b8c12a4db384623ffa6d6c7e9074936ae2a387b09b5305840c445ed8fce115a2afc5ed0abe24a24f4cb53194607e45e449cd805e1aac29788c389ca12aa220c8c307a50f9622083e4842708241094995884a19fa4a0c61313291cb60a489e885eb189c4e64005800a0bd2316c1c712811636396862c8a6316342984da78cca405a2b0c5830ac10e8e0d283a289df184c2774da58ea6206a6d1c51d0e5d3546686882f1aa136861698bd305992c6e69188231a3d2c5e268857892fb2c6c4118b168bff19cc28d85a70bfe25f26cec7031b39367e2fe83ba9b3b1bf435347078b8a1c1a6cdc7470b5e153a6ccc51b0af5365e3a88814897312e42f045a58a3616947fb4d9581fa054205ec601034202f26c9c1710ba9158e06485629b23006401381889b1f027464d4d8d90ae179431190349b171b248244d8995aa05426c3c8e7112d25fe2f0897f10ad257649b895c957b05ec55e4d8582a205642d581209b07189c0c184b48ac705440ac80e70b02158a220c449088135e63a385b30f69)) (q (ReplayFast.packedGroup 6 0x12c42a748db821a0c2c26e48a580da0c1c13340b98172039244bc6d70e3202fa43ec5c706b521de751890c90c3067c0f44845825a049c7394069834201a2419ce7b026e3b1205ec19d017920ae807856b0a4920962d9896689df129c27747418e823afa403c7671fed1f26042809b036e3ffa3a1c2930811003e5eb83b5001d1cfe17287608d9b067c48146bf856200aa356c46f09351a7654c8a97103e2a6a349c1cb08ea402a338c7ff0856204a30cc7430d4d17464b1897e81b7036c071802a8b6306a40f545a3866222cc82c82a2817f02fc23c4553860e1b946bf44718b8a171c324864b08e1120629484e309550e163c2855d0b450dbe2fe83b506dd015602a80fd023e20a440e8d1c86e31d2c2a9436f81ee09b4038860e86db330c653882d19790d7628082fe840304d42ae8a6a816726042404009801208041ae80b314790d760fa81f9151100261ae83850012293a1aec35d164d0d9600e801501450d8e1b1836503aa075c76b82731dbd0d8e1b18ec903b23c521b1c36303b23c9c1398f1e86c73b341398eca86c30d8c1b685b106de0d84798436583aa075c769436386ca0d8c7b6836b1eb50d8e1b183711ebd0d967898f1506ca3c722d8c36d1e5a0da479d436d86e60db41b38fbe82d3071c0b445ab8f0e18622a8c6771511144e7d38f6304e63e12288c7850c31143e287803b007e3cca287cf15007a3d8a286c1bd0a12029a07ac03301ea020a226c897114a0a9e12a8007054d0d2e5708adf0a190bfe361870e8117189c030802b01161432066cc47019a2b441058b3e819b311c1a58bb51766033417f8c32819b144421880cc86ab04242d6844c819b0f2c60c839b167e067c8428c0f111230a438980cd06ae0d54347869d002e092c15b82cf0e92143a066c33d082a112c7d08c4f0ff21fa453a88d511920332288c3c51841133e03185d0899b0534261c1c703d10d2e5318c47041e2cfa17fc211167d09960d0810103d1078e04d86270cc612c411c85b11b0614340be806101b215420cdc19b1456083457f419b841e084451441638d9a3aa202ac05502c620944178d6282c7357c4138d64823f03f4690881f1a3103f6410882b105a358202acb1b1a35006604d80fd07960f3c02a88890846126c233801902a2009c0ad8d84804f0054266401980aa108c24d8467023e22241e78861078a0f2c013801901fa026c64d862701ba035c40384cb031e056c0da873f024217240b0898302c6299c15d8e4d0c7219ec0b2d0611649058e4838c4682b7004c00f818f05e9047e02a8423079e21841e283cb003203f404d8c9b0c4e047c0b182f5037e06741ac868f0d2e1a740ad906320920b3467d80150d7d058e04d80fd00320f2c1e78861023e05642d58151043601542118889078a326c313816318ae1a3c34b870d12f61444267818f002a013c67d8120823f0374261880680ab0f3c43083cb004e006407e805501ba201c0da818f02c2059465d811f17960bfc0f4411f87960594013809b193603f402a80dd078a325465d87e7108a330464a819b196e170404d8627099632cc33685b5130627ec07384c5023e078a0b2c6270136326c07e83cf078a00644308055100e03741e5818f003e1cfc0da816b004e032413281650696421443d84990ce21a4c66b8cf115d62e6c2898c8a8ce3333c5c28ceb0ce231d21a5c3c5004e03f404d8c9b069635046678b8517d633ac3568d38869701541e580fd00320f3c43088070136326c01380c904ca0f143e4834b17ed1f260b580c90f922fbc6698b9319da071483f8661082a077443b88cc8f93026c64d80dd02d61f22403c09b0c4e0bd40df819d15a91f263e8861520d6246445e865d0136189c0c7801f0e7e410448886f10de62c243e48bd319011f265fa8cef20fe3352349c6270136059453c819f210a063c820801f02c21cfc0f4814b0d2619743e889110de22f0c584469399a62e4c6768c830ce30cf4289c415049e3dfa1a5ccd719e2358c2898b9a84cb0f2c1e78c43186e311c59d8c15184e19740ba895f082a070c0c9c833124501561e78861078a0f2c01380190136054407384310f921a4c218849b01360f2c1e783c502a2326c07e802701ce05642d5801910c210c43e48193180601520c9cbcb196632bc65b8c990ce2078c28c85c10cba071443e89290ff232f20b2c355107205940df40558862026c0a883c5079e0f2c31382f500aa099c132830720c60b3202ac09b0c4e06fc0ce819312d60bd41e583cf078a054400c886108621f240ac821b004e03f440384fb06960b3402a902086970544073822d115a23a446d834b192e357a46dccd716c6331c46d8cd291d32e746ab8d6319e6236e20a837886970d2c40e8cf086970d2c8128b9a915b2fdc40acbf5103a2fe2403c51120c619ea3e4c09b02a229e40cf90850f91078e64a81e319311a4e5d78693188d1f2607d8c0310f6013c1668c2305a91cfe1368c3b04c907460b081d08d27307c60a834b184d009e07e809700322184013819f033a068456a821b0d261cfc0fc8bfb033e208c5ff473f973e208c5d146938032218401381a1033a2b5410d819f1052207c5d081f917f9009e04d8627037e009c06e804f0d2610c416a46938c4e026c0138013037e03740a8804f002a10c439f8693059a1afe04d8d8511120ada349c2cd0616) (q (ReplayFast.packedGroup 6 0x13a66c0864109d110be0c686bb133a10bc4f3846d0e3e1f0c274c65315c110be0c687650d7626c450d902913c610bc81489e30fd2065c35689d9137e2624439895b0792271a136c3cb13c506360c6826d0d3e1a8435286990d22181440f8a1884db06342918a08831b1aec3b2866d04da19a44d4899b038607cc10389b9132606344ff85190cc228543fc87e511ae215450385c109d224bc4c3841d137e257c4ea89df085e1ab246bc44f08a6279456589d490ab215445185fd13fa42142b089d48cd309b4334820b103e267a451c62310ab199424f801b00521784451883a84db21541368669903e26d2136c85504da207c334426d8d760f1413686bb033e421433a88550f462cdc010869904de006c34883cf079606f4387824b0cf6207c4e448558d7609b43b28863078a067c84289d513ca112c3f387a313fa127c50a87f90ac20dc44ff426d90aa1aec0cf867500361a643488021079e0f2c1e2824b166e09b431381bd0e1e19ec4c848c3841e1a7245fc0970e1d157e461855e91471f7c0c44867820e21821b8c5b301c20dc2423c625108d1aee43386bb105a21a64108a148d771aec50648678d0a27ca431c5f71371215642a89b9131e083c4d048578ca62032383c7ff0e0d1f3631285e08e0f19d40e587068ecb280c502881f14010f8614d83e08ec7192c322860e8127024c0ac471b8e2e1adc399902d1fd11b6e32088628d7307e45f345178ffe145a21ccc8d087233ca344c7630d021d922fad05d1025157e62688291891145e49288128923249c18143758cca20ea126c2971b7906ce7508169826639f202ec46908de06cc634846f08d201740b441b3892211a4236846f0a2e32346458b4b086a31842af8c830c4a22443328c5514ea0cf420a902511aa17ac45f893510e606cc12683750f96215c24c83cf19aa302a1bac375202209dc1e78c0a8abf42a41e58c548a2f0174237855f0a2e27445a7455f94e6083c5a84517841e207c538449180ba11bc57284911446083c5564491842a082c51b416994d2083c5a2405d892211bc646849108de017440e8c8a80bb1244234846f18d205a42368c61086a32246458b4b2052315402e8c8303631f7c33e405da05231541e48c0b038618843fc87e9032e273c4e9866f0b8205c432f805d1b5a17d40d8886710d21a0c451892b1036131428b87530abe315c63d45f58cbe05c41e48c0b04fa24443e5867c80bb197c0b885c10c4219bc46388cd10e6403449482c111f2262454c8a5d0362206c35c87cd00fa01742af871b0db61a22275c583098e170432e84a711ee228c2fa890511f62274275466b83ae06c20b4c49102d211bc56b4659903e20a4648449182d211bc248881f15b6082c5a8449195b2082c5a74169879611a4237816918da31ac40f8c6882d311b4237816918ca318c40f8c6082d319ac23789d718b211bc5a7816913b619642378c930ff219bc4ec85c1038629d424888d706aa24b463f8cb30a3231da4edc46f1915275e23789d718aa275c237881f18b5275e0b4846f21522d440b490a908de274640f8b4a8cd711bc4eb416988da11bc4e8866b02d2275e4ed8cc313ad19ae632881f18c505a6237846913a205a4636881f18d505a664383cf08de11b423489d1079632142e186750c4a2f5c0cf8b3709321c4c332866b18b6304419e841519aa06fc42b88f31b7e05a266ac1b910723a9c7d082791efd19ae64381c313a2196c33a819f08da11bc1e58c850c4a2cdc33587f9103e124462c8355196629d48128c7f18ee23642f785190c6d321e23789d116a2207c5a74c85990e207c64249d188d211b42378c8d18c227444ea8c690cde1fe45a583cb0386322c62a8a75204a207446b85ef191232cc1aa8c7520f631ea663ce8f04f23d1a661c81f13a132d60ec81d71da132ce3a386670932204c2d987470cce193c3fd854f0f721ed436182f69963262c44e8110995f10a433f4c9b984a0a7a64cc19f03d607a4083847a9383067c4e040c38396030a299c1db1fd113ae27580770a65325e8228db288bf184c2538583098e117a460c7d111810fee3f487f914ea0fec40d4c578b5a15da0c8c6670321313e2358492988b065c4ad4c3b80863a62614c0b71fd523064af841502ea2302611d02d046d21fe019887e85df3ddc77f82ef1f2930861d7878a87db0fb40d94c0f84d21e44133869900260722604c07d02e21182601c1f50d39300634b870e87e705d432f8ae286f70fcc1bd835689a7134c08e49678a86259a5f5c6c31d512f7630783b718812f0e312883a9773198c4ee406580ca06dc04f46f98dae1be25dac0472029205e0ae87bd06d6205a5d9c5cf007a1ef41b588f097631d243384ba5971608446a14aeb8d7a12b4574d019046d2a5e54b894093bb014c4ee4ae18862423a568c20715d12b2e08389b68ac726143074533898e14642b185328b1f131c2c785669557209c4108cba9537199c3a88670953305c42e94a97923229ae485811092c7041c43d899912c6054252ec65f1b25293e00e80e4944f199432a49c599aa336c40f8cdc899b067c38984cd11e5270e7fc85328a4b1c9c29249bf88a61d743fc881a9303150c570497b8ae21de2483c6cf1811230e40e881f188921fe35788c2854f1b7438e82f1054d11e6823855910fe1a0423c46f984aa2aac37c48e98cc6) (ReplayFast.packedGroup 6 0x652220ca170fba11020cac4310e9213ac59186710cca025c38f8a2510c619bc1598995101e1f2c1148a2109be24843788ac708821f943f987d90fba25d46ce8a17201a16b40ca49218f62248433d471f89d610c4591881f158d142e15d824d1b7a142c0a844eb88621d2436d880f0f96288452e83d50e821f641c987df0bb241dc26f80bb14921ed43d885810b6a16b43788a9514a234a456384eb0cde1f943f98975201a207c0cac19516162c1c58281ff8cba1c7a0caca69032a07fa275ca011892355c58a8d43173a302469941ff83fe2e345c284eb16f929a632b81f317dd2976218849b0e92203c11480970cca1f6c570864f0ffa2944185830d00a228dc3d84a519062327c15d824d02a1292611485470ef5285e3da86df0f71267633287fb0fae2042028c4a1142e00a2011c99d0046005433280510f52188c80a45478ede00a42a34a398cda319a51bc6ff168528b6516827b04f239e2516ce71050a3b62515ce731daa09f47704a238c9e3b3c5a14a21a14e12645118a2107861d24407824d1b7a03740a84a2785c63dd2512cb3b159a07cc5d74a05819636445024a23a14e11ac2368a210e9210c440783bd0786009c1268dbd0026037481c81209443429c232846b0e9210c41cf86db101e0b3c1de88310eb616343fe8a1d8b86289a0ffcab3165607fc5c949e393c62e5a50dc6970fda2d9a50cc81f14032b240fc8a00942f16b42bc498f931e2f6a504cb1517f207cc5ce4a079962206a502cb431279280e00f8013031d28060ff8aba832705d432f819312bd27fe1058ac093fb2d945ac49ef821a072229ac597094e14d2291c523179927b60848bbe93d703140f447a98cca17922e6c7210f5217324f3d0610e1d279600a8ae693c72e5440f8b9293bf18e4322880c8abf157c06649db80463a2245ac697116927663338d9693af276452489d7175d27664ec81f503f2297a4ecca3504062cea4ebc203041e2c72208c9d7082e10445b749d796b6104c64e49d5962608245cd49d3861e018c2b8814d02350e1e1c38bc0939f1ad401c84aa8237030408d49c98d620a0c7f649c78ce61de2023c751008d155633385548c3b204c33380e48c2f04bc16e80b120460cca26fc61d09be184430b8b128c7f193c31f8ec0936326c456249bd841626ee0f98bf4937304bc4b440a9802602a24dac1f3136307e40fa8a2a934b081c528444b82ea41f21f6c44b049e0fb24d0c74b01c215521bbc37711a9267e7d0878f1f79267600a8e86933707e45f24991840e2a024c7c1f315ed07ee0fd8a408d8f1b1c3d8883b8d861b0441d4981964208445e5492f83ee24ba4adc8f3037d135e37484d6925f08445fb492d809e0c0a494cea104fa3eaa43ec5c910f9245e1758332920b1e1c38b852f0e6923ee6ed82811c7d23e632485c30c76309481984fb0aa923de184849291af2d0440f8b3a918b09ec44f48a1875e0c443c8489f8dae36d2023c0471b1521a605580d290ab1ac413b88078dae1bea3e1c14f05a1091e17282468b8f0ebc244438d871a1f0a200c5c70b8610023e1c0491b81171602085c50b9202dc69b4219826214a410c47af8dba0a8c6c387608eef40d4483883a8ecb2e94684468d8d161a343ba471f8c262312200c6c10fc10ffe11b83831fa10e1620083fe843312042719031122e0e12109c19b15fe2a241038b748337084c0cd8ab504322872306c60d1f6e1e4c7dc460d8f061e247da44ad89ca12b21b7c60d06dd08061758200804f02dc0134531898e14c21fcc03f07f1117e32e845e87f7113c1fd4707807e2baa240c6b5090112be35e84ae8d4b0c4c610437b874e0dea34fc14b1301195e30b8a5c8a431484403450d853a14321f3c29307cd18ae44f8028849b011412640c7818e31ca302c7af0051004624e80108a63184c29845f78c4a369a2ecc0e11ae115963338d9a889302742b2434d88920d32257c03f095d163e450858e8a9b1b9414a8c4f068d15260cf8e9510f5148e0fc8cbc89d312342ec44db853236f21fcc6bd0cae08da081c04d0a921534081901487430c541d043838d6e3fb2058c2dd01620b2a0b3c38307f2059c655434986922a74588820717310d261a48a2d041e2ada1a4c215069112e61298a208227044c53b84b91449044e0898ad116ad044e08984b9842a082c51c44518cc612e2217c42f08a23d5413d8f7088a309dc1398fb2885f3e447bc82811e91102e35b8fe886932a741058a4284c7157c62540958c4e02540df42538eee081c10a8b3a842f0c3c60e41fd8662412c129418d831a0d240fe8450831b06345938aa9042e2cb20c6c40b04c500a60c680290bee13a44f9418d8052077c0fb8b1e831716d43874029831a18144f58605085e266c4d486a50c0a10bc4cd89a90a4618ac5038171003600a40c587650d3e1a642348a150806279410389931826136c4ea46a5841227ca217c5230d4a2224302842f10d227ca352c605031a27aa1ccc83b07321782334c1890bc9181630285228c57199438346058d0a10bc40f818d211627ba291c9bd1372207c21744e983f208144d2442f831a27b421789bb13622834108820b13ee22244ce442f8c562832136c1cb15e9063635086a50d2206341368a170d3e1a64302426d8d7617dc35d818d0eca26ec50d842f13620f144f3844f09d201743ae83fb04d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc66b8ac901ce35343ae8633019a0774064821b153634c454b8d40819b1d743f4887110ea229c4858683083a0c0440d824f0c6203342b485e9098e174c2528d308c671d743f486330c6a206c4c3898b201a22744558569060217a4263824f0ba634c425280cc8bff199c2ff44758422322c497847505530aa44ea438f84220e3a2b0c6411101148639886da871f0e3c55544298b52148476787dc871f24bc1c7841319e2282c506840f090a082458987b300a90e3e527821115ce19bc32f8485141a282c66b87e9088608344ea892f153e067c02a842919e2070c3fc89c3136611ec6c0887b03de194c0c08095021234c46a6838f0ac235024e1ca0b141a17044f088c3020e16042d685b5099a35040a88d4d1a62146406484a7138510a624b89d5125e335c21489c10d9a26cc1e680cd0f222d52573c2111ac52b962d6874915661ed450b87670fb91ece55e81cb033e1c4c1328ad50f6600aa56dc547094640740144ad98a8e0c7256bc52f1f092b4666c8c49049e323221ec447087a31a2564c1090d992b161068aa08b6311dc2d84ab388564202555c20d153d25de2638583121625da554c7091901293e1e089d4944710cc57c49eb8cbe07744a080c9043634c24a8c4c70b06254242eceff10ba3e524eac21113a9278e0ea8f2691b31dec10b89ea8f3314f42a286548eef007c0ce8ffe8e8b0b3c62882d28a2b145464d469d8f323ea2326c64d03d1177e3a885de8c6f1d1438287b88bdf35544108d5689b708446aa4075820201d2203c115155604546888209161506561398f64822b278c2038777080e065408a888909b62aca265c6270136132a26dc1f9080f065408a888914460e1c56443ed95ba0b3a08acaa9022a1ddc676411595520e1c34e820f032a293c1e284db0882355c669844f0ff219bc0e1819f0cc2025c1e58c43196e1054812833d080e17bc1f688d90c6e017464185190229293e5548387149d2aa65628aa91aa52b16562881d10463552562caa91aad293e34e820f158925360098a4e91a72ea42dd482f8c7a193c408419593c60654105894c832b35545858ad71aa6065484944db8a4e20bc5688527105e136c5c98d551aae20746a98ad911a62fba56ccd551aae20746a983871805136e293882f09b62b465688d5489b7149c4178b0b1726288c26d90929447288c6aa4ad7903a355a568c9951447355c40e8d528323169c0c88e8b1445163e4df875d01e6163a08acd49022a07ba564cc0317dd2b160fa8bee905f1cec4f144c18b6603840ac81b909811ece12290768e771ecc39d882e8f671ecc22044c18e9616cc1b88a7909811ece1078a990d391306562815902aa130410b87b28e771cec22048d388620f2c35688d2958b40cc168473b8e762aa2469c7470cce2b8421887fd0ff6234c82f883095832d0c29f4ab397e2208c5f94a998b660dc40708fef09820562417c82f15312aa6554882910463572554cd5b103e35624e5c9cb15662aa24a6cb0f103e2c32461c5b313c11cee4a688c28c331cec30c4ab3903e3452417c82d105e3562556c06f024115fe2bf80289397209c55440d981b2272a555c20b1566084457e4aa99a2e20b46ae4a999a2620a468a4441888234e23bbc38711850e663bb903507312a0664b82310fdd1dde493877717823632534cae9095d0d861ac83609347012c1814105821216b453485ad0212014408289a30452089483849a3821201442d689a3020a29a60ab804102a929760668a5d14d10db61b68aab1946207c65249b3935a20b44138c92935b32344108c8a934710c41d1c3a3135a269c40f89b287470e8c4fc821114210e8e1d189f11042282a1d1c81f104e27d2082c10900560e8c4d1810494d330cc617881f186929764168821189129466738ce1103e33921c3c749070d28863ff886d0c821032490cc151832207c60d45f38212120a248c625037217421c3c19508620f1424d83cb101e0e1c3dc87b10b5a00a42488a210c7218ec332875b12421efc3e485f302a11efe3df87ee924310c4407819507962884332875b09360f141c387b90b5a00a424887b1079e31444904a21832a0f2c218849b078a0e1c3dc85ad005212443d8880f079e204c32586450ff61ff43be87ef062e1f240a88c51070e1ec40ca843109361ee42d688130ffa0f2c1e28029092224863be830d20e11f260de87c889231ec4407868b0d2e1a6c3b687e10cca189415988130906067c49043878862203c4a68195079e0e1c1e5901f11de1c3c83986e30cca189424888130ec606d44bf85e1009a41da4a6c195079e0e1c2d98fef0e8e285c4a6437386e63e8a500c68f18012536333870f05fe1b044a643878032065626d819508621d2416980dd101e1b6c83887ff0ce210343328097070d136e218819520e21d2440786cf044a0b4c06e80d70db6288424d8dbd012e136c4ce8a010f62151c02889af090528963c8848902a12826272894a9403052c57d489f85c60cdc44f494b80b61b5c4a5492190062d0c3d886e90dce1d8a431cf9f05d63bf2028c4a300a11f161238f748e3f0a3c3728d6a8aef151c18d450b8942128c2bb802889d7267435344419a76207c69e42b3884a1f120cac4eb08622c8c0ca8a01141106563a484eb0ce21994218809705560acc591880f0452288438f8863088216b42859077029e) (ReplayFast.packedGroup 6 0x3e2a3c3c78705263d1a3c3c03105263ddc7c58f8d0f0e1adc4adc141127f125c4bc492f8f361e3c7f1492b96861872491ca43169a0c9c5bb40718efe248c48b80710d511af67828eff1e1a3c2c35e85aa8d533ddc7a38f8b1f1a3bec20588e10e5501c63bf851f059e01c416b83050d523d4c7b48f631ed63d8438b86b5091a409a354c2d700621aa41ff8887116224ac097833292573eb446dc71b1f5d1aa67828eff1e1a3c0c11b88e109d101c60388f531ed63be41758b3480e31dfc167803107ce01c43548fe911d2223c44388431162236c38a407187c60edc372826b00e201cc00980bb0e1e140c2da87630c391c567d687151f5d245e1678553122d248e3bf8293122f3ddc7a38f8b11ef102c44388b1028223ae24b833891d33c3438d8f0a91b71cac0978fcb091a25e2455c6df052a23da453c2950aa5220609489688d5f018c3574879828e290a3cec79d026a0b8c22c833311d634b2337cd990cdd21d60dc8e8090bf019c14a83d690571bac39485710ef91fae437887e8f5f156c2dc479589f640d23c0c2930aa51d661db860e89eb019405184f50a0a2f721ebc041029e0f5a1fcc52907f1113616c86d70df624cc226475582962b4c2df473f848e361c319472b825e245a364c78114c11abe0a680a28d431b9438746918d923aa2337c55d171d19b62978a3e8c7f14b409d8a3e8887340c68884a719f910de31f843716e2110c5af463f96d22dec2278b608b2f1cac64f45918b2234ac2cb8d34889718fc3ab844a8c7f353c3ac8c8c81df03bc0788b488baf2e2c2538b82899b1c8c2c6885f056d130e16788310b1a25ba228c9b103e62692225c75518f508e62288238888f07d454f441781c23322209c0791d4d0e66155811a867f10c43a4809704bf1d1440742098b520e645dd40b3841202ca108c25f053d02ce10880b283ef3a847d484e31f4d02ce33681f701662fe2106c6651761034604d8d68816702cc41080d083c73a840e3c1251dfd034610880d10c7e27040f1848500aa1d240e384330db6219c56241c7890a01543a48cd919e62854508819f0cea02cc65e90a91aae170c312820d15421c4c43381071d2a111c1aa81c70db6260c26187db0fae0afc5408ad883c72b2c56240fd9d2a24fa068c63f067e0f1c19f80d1016603f41e08211142228541068aa106aa353c67981c3082631240598cbd03c6355c260865f12be05d45d28923082e21e46b68d3283c7284450a819f0e26312433a84850b86189474a8549001e078a213ca7902fa018219fc0d1041a084419f44178c2a1bdc2538583132d0d8e2e185391586183a19fc0b3090a33646798439154211ec20985d71aae42a465e83cd08662b442668f8281a30834108819f1206100c5088a151542040407d80d1157a109c56a802b03020f341228c490f220d8a068c211041a2a840cf89030212353c059840319b2284c5079041090a32f420b8055092e2ec454d8749085619945d28fad1aae0f444af844b07e62aa448c833f01a229ac699444b8cbe02cc30a87d1089519b641080b28c7f02cc4108211162918d60708d248883197c33084408c33337c0ab454f8c32153a008c4e5002118ce36e873e887b192421e460989422782300c68b20e508660198218895b1abc256419b890a066a1b7c60106dd17de13e8794894312842fb4607806227222f4c52f139d120601984808b471ac46dd457f822a2dca228c62508a1147e0268966817b181c05e44db85c6168a21ec63d105510e621e8438899b089c60744b78452236a1d9cf3703aa3bb21ccc6090fd63a4a17dc55d05f61eba1a7c34f11050e3e083838f12c502ce108820d016508e62d7823911d106164418632816727542bf80b31aaa2a7c0c284b7125e068c31285c31416283433a85491d2a0f1c3898c47075e078e1d9860f0cca1d240f1839914f225fa1ccc6650c4a05f40dc802b00c2099426a83990ca624f454a867a896f24bc4ea80b31aaa282c50684db090a11ec2a441e38b66078c1b880e10e96285c3dc84b71ace1c3a0c2c4db19e2104c54f80b31aaa27542bf8185125d11d63728736830b070c3128a0b141a067c56589e11186041c4338cd70b6a13346a08e950c82358c4bf81510cc205ac0c280c903ba32ec23a887089b724bc2018211155624bc4ea84db0c4a18d42428675033e072c38985e9166e099474a817d0056084450542398a3e08e425885af02fa022a28ac5190a29136e05984da8c6b24bc10889d5157a283450580b31aaa18940c28aab0c67067c389895a8c6319942d98747129218fc50b87fb1fe917de34886a115b515fe242805489471284251857e8bd3067c7f945d7942211ec50a8548821b04344db4105962204146b045d3805216b428545698b66268228ac5831ced130e4798d9488a3060c22844a586121df223ac8d114e904360be81830219111e08388671306194c2ef85f6820b271465c902919dd03fe07f8104882331d4667824f186d0e3e113822906310c061e880990892175c3848514855319b47f840b3842224bc1c78cbb15ce02cc67887f9038605d45058a0d0cde104432f85cb0b82121410689d5153e01542608d41055224ac28c83551a990aa6438891913d50336261810481670844497838f1976358c23a8447082e05d416b865f090a015410689d5092e0aa42018a9f033e)) (q (ReplayFast.packedGroup 6 0x15741f38eab10321234344884d066902d605a8e8f050a3d9a05ac28104fe3ac202fc00100ae24bc16a82cf00be02d47b48e8f1df21c5c142812f05d63d9c28f83e71ec63d8435a81aa816b02d40008057125e0b3c140827f1d620f9c0bc8eaa816b017c0008057125e0b5416787b10a3e02d47b48e8f1ec63be438b86b5025e0bac1f38f61035712341a040b585aa1ec402f800100ae09c416780bb045209fc73e83e71d56206424680b501ca174c0e4849b01f3078459340b5802601242048e8307522dec75383bd06ce2d7202fc00100ae09c416782d50176052c18388e1114a01b413581a90d2a0adc239894480af331c13f82731d2d00060008fad1f5e1e0c7a986b70e2e015c75082d500be1ed47d480b50a4e038439a8953205608dc7d385410a96139c16a8fad0f06385c70c82cf017603e47d2817990322e8205acfad1f5e1e0c38b8f5305aa2b7c77f82fb1eee02d47d58af3052a3e9c2948c38816b3eb47d787830d6e1b542708fa7016a251c0bc86c91f6213640b140b59f5a3ebc3c186b7126e1c5202fc2d500ae000475080411f5a3ebc3c187171ea60b3c05d814f01ca00ee35b85270a861cd46118fa680030b540d587b5007624bc0708a430002051c7b2400183561ed4497803b05aa03845218001028e3f62000c1ab0f6a24bc01d82d501c2290c59e805700be149c05a83dd0d6e16ac4a78953208e40ac1c180010e560a4477d81351f0d0f767eb81351e1502d616a80e114862cf429382cf017608a433780b511d60a442a0854b01f20f740a38fd687bb1adc2d5894f12a6210c823902b116e0e0c27480010e563e0a07cc38501f1017e4978eaf01c221e201dc1ab0f6a24bc02b82d5059e00ec7b48f6b1eca3a3c38b909f02923be459e82fb05223d1a01dc1ab0f6a24bc01d81e51fb100ee0d586bd11ce1ed449788e902462e1c59e809d16fe0a4414e87850dba0ccc45988af20b224c401d8f8b07ba3c2a01dc7850e2e00ec2c1876080771adc3c28f871e0e017c306823707063f3401d8af30df123a616a909f059d239e56f82d48df33f547c38f350df209243f88fda8d7b015c49781ab1d5e1ed40f244e189c20fe216dc6b70e2e0b9430683830002419416d41ab925e0b540d585270a861af47f18f6b1fa61adc11b9067111d1af616a81ab0a8a14f42a18527125e015c16780bb01c21af46ee8ddb1ed23a3c7b187170d6a1cd44a78843208e22dc2748f61070a03e477c82eb05460cc47a3848510be0c143d8892281f30c2c07c8c2a8d7b06ac16a85430a4e24bc02b82cf11ce1ac459e88eb052223a478586bd1f1523ae59e829111d23e2c7e882e5046e2d34443830b116213a47e448e980e2253c4a99047205608dc1c18f8500021cae17282da8d63149c16a854311ce24bc3d885af10be23a4358872b0d6e01c4306894f046e411c1518f0491d30a7439648e79d663ab461180708357015c16782d5017606ac75a88858082053c07241ab925e015c16a81ab0296053c73e8e8f1d660bac24b87170d6e409a0d5c92f00ae0b3c16a80bb01ca00b4020804d1d1e3acc1ff87170d6e06aa426c8e7116d1e1617282eb1df51b7636a86dd1f111cae78586bd9fa2076e15181db046d1ac67c28efb046e0bac44388b1092e0cc21f3c30507cd19be2e28d768c1b1c5c0d5c88f10861cca02bc1ab0f6a015c7d48fad1f5e1e140f244e78cde3bfa0f2c6771731015e0d587b500ae0b5449781e51fb205140708a4283cb24bc0d587b500ae0b5429380e1148605147b28fd70e2e07920d5c1ab00ae3ebc2938f531f5a1c5c3c181e58d6e3d0c20541ab80ae149c16a85430a7a151407081ab125e256a0d5c92f059e0b5405d81e51bba376c7b48f630e2e1ad439a894f1086411c45b82470e5613a47a38ef903563d820f2c92f059e0b5405d803107fe22144478887208e210c45882470e5613a435e80711c8639147c58fc903572384183838501f3079426140718d6e16aa02bc0710c1a24bc07c81ab1fc63f647ef8f6b0d6e102c0a284e700622234447888712f2252c4268933116212347c680830df60ccc7e580570da60b5c1d7826e835724bc0d58f691ece3d94355814509ce2fb449988b711d506ae49788f71fae3f7427386b10c0e06ac5f648e1860e331207cc07101f218367a98fad1f5e183438d413189b213940b18fa681f301c4497813101f23f8c7ef8f6b0d56224a07cc92f01f23da47858fdd0e56238430340f9925e23a47b38ef901f21caa474c92f0816221c458872b11d1256e7f188f71ed5224e018895a82630b540a5892f00e21ec40a08a4280e30b540388893026124fe7eb8f69028a00c404184d909c62fac7e8489385aa1e047d48f531f5a3ebc3c2871a8f03016c49787811fc63f647b581450062102c44682b5109a12040418fd309b22faa3c0c24705ca224c8238887115e0ccc0a28f6508163f5a098c2d500e20b3c49f8f531f5a3ddc0188fa90816223415a884d09023e9c5f584d90f023bfc02c8131010524fe49782d500e21ed459e82931e8e3e2c7c380310d6e051449f407192ce01c24cbc51f0f0d25be38b873e92cf147c4b3878792c61e6c3c389639fc63da4123803103b60ffa3c3c8f71ec63dac35a871720ca091a038c0710f0e258c4b3cf531f5a3ebc3c1871a92c724bc59e4917859e154c48b8f770f36) (ReplayFast.packedGroup 6 0x11cc22e832713651966117863385320b3a309c2cf0e5220c2301c7ad13460f841a345f9859e0b5418480bb213a015a2e9c04b0576039405b82dc868f13cc1a345ab82961ee22d0c6631075164e2c9827304f63d9a2c9cf4705023e221c4c9b30711158e3628299107d14e67c385291f09069e3cd87a51fad046e3cd87a11fb90236394830f023615743be81a7011a19d437385391849155e2ab8fce8abb0c3c48d45579e0a25a47c2454b8cea158a0f8c98503e11506373877c8a1713b416744ff8a1604a427f450b9dda09ec76b44ff9e1209ec77d42dd85ba3bf416c8efa889b3c2477e8f0b1df61c64355844c89eb0c5c24d4497873a125a16ec2dd144d13ce0a281391dd513b6186849a89d33be478083671de912de1c2849a894b23147b344978dae07f2210c7290dd61292153c24d1d4101ae0228420800300040358fad1f5e1e0c5cc800100d63eb47d787830c050676297852d1f4e1e547d4400180021ec40ce8299052b203c1c98294833b1ec43da806b1f5a000415387951f4e067476f852f08c72e145c4881f1715067628f819d1f4d0a9e00082990f6106763628c0d1e4e00f435a804b134636f41be8fb1033a3e8214ad0630cce203c4098c511d3d01ae14a80010f6201ac14c8667101e14fc6de864f0096014c2ab406b80d60a9a041c02f01050e0e77882e51dad0d1606088e080d7000403581e5849a203a0c3c49708b901ae25b892f00020794362834507062e1c4d58b3d05a60894388870d09b21b943708463184a418c27d84ff11f2000c0a980c100d6061c1cb446388c609e476b8ad71f1512de1a2838700020d143da85b5206a0e0c00086c50e1e1a5c40783dd920e0f7210cc21916ed11563c28f8d05c63c321a2c0010d8a0e0c1a28c0d08aa30941cb906288ab0e0c1a284d908aa0794169892f08c6050424d83e7096d139e52284e19482207c52344b7896e28d21a2c0010d8a0e0c81a81e50e221c3c3da86e5068a12bc25b8e751d663ab42978a8f1522207c54944b784f23b5c7c5866d1f090d1681a892f0f5e0d1473a8eb31d6a3ab474b87170d6a18cc4ae8904895f298c532881f14bd123e7c78f850b9e3c7a22ac055070600040f2892f0f6a11542dc84d909f6118c0a08473948a28f44168a4088c739d47598eb51d5a17a438b852f0d6a21ba22ac6c5181a16a481a870f0d2e203c1eec3931d72211c1ec4383853200021b7ce751d6614bc75643479cea04fc005434582723bc4777896f1dad0d061a08e75025239f21a0c12f02723b1a195c1391d690bee339830b0ada0e1464f42df991e196464441e583ca0a9e3d88295925e08765cf8345173108665cf882d17310796000804b053207866de880e83570a1413c8f88833b173c40b4179953a2a8c40f8aa482d3392c71c85cf1b9103e674e8eb51d2e0b6419888b3115e41642ac82a681e3091c172904c81db3c0c0978eaa81d305040b440e38dca0dbc1db84f281633a7475980b11cf9027e43182df05ba3c3202fcf9b1d623f7430b8f0880030b54000827100be3eb47d7878301d203b4071809f1eee32a47d580f10f6a3ea45218b990b42164c5bf85a5171d03c670b8e190a1a010403290610a0e407c38740e381d2017c7d68faf0f060b540a780f0813f03a403380ed05aa010402f8e171c32000413882cf017608a404f80a30c4e1694014802b033a08c42498307060a038a076c05f1f5a3ebc3c180ed01e31ed40f28fa881db03a416782d501762212074c05f1d42017c1678f53000209d47bb82831f560f9c1388e190dca0dbc2a980e39dfe3e940f7849b091e03e202fc92f00020b54167805f01c2038c07480ed02f2066416782d5000224bc02f80e101c603a40bc80ed0f6a36645218b8f06460cac5a68b770642017459780f1028e3c1a0ccc2d50a4e24bc2a180711ed23dac77c8f630f0a1ad40cc85aa80e324bc1398f8d1f163bec3c280710333210c0998497116e0cd20bcc27100ce027c0bc87b114860c8c1958b4d07162dda0bcc85f068e1ed4521832b078a2dda076c0e905aa017c07180e1000209c416780bb00c61cb42d28029023612dc08c40e985aa017c070800104e20b3c02b80b50aa603a47b58e8f1df204bc1f38f611032291a074c2710aa61bc4293892f043a09fc7598eb51aea39f438b86b70e6a05e417583e7129e254c4ab88430b02150c75588e5126240c445b8ead10321234257849d007e1a243af8335095603b407480f10db2184c41e8463033213b202fc92f00020b3c16a80bb00be08647b481ab1e8e32a47b38af31ec622143da82951ec906ae02f82191ed63da438b8ddb1bba0b54497800104e206ac7b386d503c23d9456f8ef905d6157409a8761126222bc24b833483570b3c45381aa843324bc00082cf05aa02ec140827304323e247c58af31f0a22143da8f87052b14a45c3421985aa00044978adf05020104138806703561ec47ef8f0911f639047ee81e11faa15745c38b8f0a5215f42bd90091f9e17e431e8ec310ea25fa0f0c0670082053c27a41ab80ce0b54020800104e20b3c05d822915e6217c372850b0f6a124c01582ab060a314c5c38ba116da2cbc22a8a1e80bf000402f8f6b04fe3ad202fc00100ae02d43728271059e154c497805f0f6a05e47b48f651d1e3be410c8d6f1ec505e6138855304fe39f475782eb026a))) (q (q (ReplayFast.packedGroup 6 0xe4c3368ead06de1ad439c8953206217a41fb84d90b961804387407981d601e4000414780d2079400080eb00f2050e13d82791cea3ac43628c0d0a9d01e67508edf04fa3eac3628c0d13c501c60a18fa880d30b5416780bb00d23ddc02b804101ca01c416a8057008206642c94071897a0b540348f7700ae01040328df30b2614348308f87059e0b5405d8057008203943018677028e264c28d406985aa0b3c05d81c7008203940348ca9097a01e47a98f6703320b5416780bb0082039403482cf0f6a1ca4038407985aa0b3c05d804101ca019465482731c2e3eac286906106ba3e9c35785af014e1c3c0dc86c10b423c9c03c8fb08d5f0b3c3da872905aa02ec02080e500e3126c18689951d1901a616a82cf0176000405980691eee3d1c02b85930082039429381c91f0e16bc35787ad00e101a625e80010166071c03482d5059e02ec0e3804101ca32a47a98f6703923d940ccc5af0d5e1eb40cc41c98cee051c544406985aa0b3c05d804101ca32a430182731c2e3eac032850d20c2002436485af0b4e1abc1eb870f152a029c0148903039201a43478e8d08ee233a364c603000202cc7d4867713e6146a0e3c057038e3d4a041c05b0105049e0938ec7025a39d2344c63f043a033c0bc466da0c61f7c612463f9a8a34fc40f8d468c67206464845d78c8225922aac53f0c9e15522b1cd091a06207c683455195162a3440f8a888a9f0754741454b83aa3c7a0a1c1430aa114b668c80b317310c9e19380b3186230bc4118c348a372b0429f86670d1e3a2c327854e89cf26b463744cf8ffa1cba24ec0b3185e083c52c43658a0e0d92239c4731fba1e0c7ef44738f121e4c7f144639f0e3e641788fd8877f152c3e9433f8a363f92111ce9d04463ad2179c8351df10a9e80f8a36824f049c09b8e7c84ef3bc476b82f11db909d67b58ef905fa3d82111c2f11d2d078e39685a9099d03be3fd901f05ed02fe02582bb01ca3e5405b8719017e3bfa03cc5cf022900f600d8024800301e47d68001007a03bc0f1821c81df000403c803d059e088c27682cf1f5a0874077822e844700f402a41e38f26158c7d541c784ea3a82077c6df01571e4c7d5403d80f2180c000845d007a02ac077876d0ede1da4014880f070e1f74273825f17823144187804503c63b7a077c0ab007a01e40008689101e03ac169872901de1df421086df1eee3eac13e82a681df000422e803d015603ac169872900f23b7c40786cf1f5a180c3b580ef0c663ea4333852d08c503ae47a880e815700f422e80790c06000416782d51ea602ec055876d0ede0c2401486891eee0e1c13b82751f563a8480f847281570b3c16a80bb00f23d4c01e845d0002184c34483870cfe039400980411d420a0c13a8fab077e3dda01ec45d00020cfc055845d0efe01e47d680010d920e1c273803d1dbe0b4c39480eb0f7203bc3be86d302ba19fc10b80ec82bb3eac35582710b72136437d894711da17a47d38f3d09f23a8404681c681df0004394880f0d9e117403c8fad0c061dac2d485a70c6640d43328fa7022a14bc2eb8b89103e2e12075c0010e52203c367838700f23eb430186df0f5a0a6c3198fa91d42199c31f403d901e1b3c1c3877f00f23eb4301800100960aec0128f950e3203ac7d587b90d5600f407780e51256149c2a186eb0e6a3e9c1778953099e40c443f8ea081df3e5400e80b71dfe0bbc17980ef01e61bac1378fa508da2ca201ec04b004a203c367877f1f5a1dac3b385a716861f74353893d007a1f047d040eb8096203c36786df051e24ac05b82ee8157117400082cf0156025c40787db0db102ae000866d08b900f61118c251f4e1ad424e804b057603947ca80ab016e27948008eff1e4e254c075803d02ba20da36ac3671e4d1af676f80ed824e3bfa03cc0ed023601e410e45d384a628d2209c2d5029e0a7a03cc0ed101e180c000845d070e139c03c876d0ede1da401487dd067e1a243a28309061e164c15d84fe867f203c301833f0cb101e622e838709ce1b2403c83230d1101e622e880f00f20cfe3ed809680f31b2422e838709ce03b400086d5059e0b4c19f86970dd61dac2e982dd121e19fc267845d07860f3c1e4835700f22bbc5c08413157101e635e80791d3a0b6474b40798dc2207c5be807915691b8655d807917050cfe1c382d3059e012c01286031686204c11e8665067d0096012860501c91b5622e838709ce00043368ce9101e0acc12686d48c67204c1598b43004a0ada076c0010c061b7c80f80ed0c66204c332880f047e025c02a46338e4a1fec45d8b428bf3407c36f8299012e0f3c16a86650c46228c4cc80bb125503b6076838708bb11740c3c187105a209c5d14187973620845ce40ed8c06061c00084e701da17e43444603844a08a416745f98ede00a43b4901f0dbe203c56087dd0c0617e2076c001030e407c07686330db308a432cc547091b267404b40ed830e000422e848d0c660c34187829d01d9061e0c3880f00021b7c32c823e864f2cfc59c882d1675061e1938387030d1b5610b82bb06810c9e0008327138e407c36f880f0db622d43ba822f0e4e1c941678a1d164a08f43f04327864e139c34483230d932d3c35ec9d116a11a2646b8b3e864f0c9c000863309ce1eb4336829b05760d1a337c81f148119b63098ce9056511ce020892a864f) (ReplayFast.packedGroup 6 0x3eb47a98ea11f523e9c27183f8825b1ed40b281431d6604b474741659ea6059475041c988261ee201ec01104e200f403882bb052e012c3dc877f000202cc00380bf016e1a7c07285270b5e05140b682d91f363e5c0a084e5150d05b602d8331116622c482c8937085a09546968fdc828b3eb47ca8fab1f4e1aac38c87ea817f012c003819d02363eb477f8f951f5602fc35584790e3241a208dc16d00bd02fe05f8fac81df017c4dc844c817f02fc36b8faa80e31ec43dc8011059e0a7c05d8041213a274c2d38029059e180c36d811b061a07c4004403d80220a6401e40079d423acc74e82d9066222cc45788b120b2156449b80b1059602dc00380e504aa149c696403d80221bfc012801104e20724130803d1f5a094c0a287ad1fad00f60e48261007a1eb400080b3028201c201ec011039200f416780bb0efe180c13882a70c3a03bc46d8f52852b3e8436a8f5284c3000412fc0b30aa107260088001016609c47508eb31d1e04b40e48eae825b1adc3bf87ad0a3e3ad4756860d046d03a6074812d1dfd086610c80b31a3d087e1e7834883cb1eec109412f8062098420540eb846e3ab203cc12f1c6100d6286806520c1004603c8011006a079405580ea83cb301413181a7834e1a747d6419d85ba0bba053c045178101e603c87b1002200d452e880f070e126c053824d02370b541678613008202ec3ff861c814f203c301876f0ed21db418680290fba097a03cc01100f21b7c01a8a5d070e203c12680258c060b541678041004a2b7203cc0110f6a141c01a8a5d070e0d94053807907960f8203cd01f0e1e1b8c477838705aa010430e80650a1a1d8a008c03500f2004413180ab823602ac7d64137826e3b7a0cccfad1d423eac7d381318d561394019894a802300d413e880f033201e401a8001093a004474b81310d9e146c6de41319eee1dfc00080b305aa0b3c0a38729025e3bec55f830f193e0e644ca894c802304c401a80790332004440784af1b7a0e4c009804b04be0d0410b8abf073104c61678001006a066424e807900221ee409884ae82db4134216413181d2126c2ae8469042d0046000880f0efe3eb47508fab0d5604c44838f2700b6087c2578dbd0726014c02589211f4e3b7c0b6801082633eb4355880f05aa3d4c303888f108624cc39c88550a4e04c20ccc0790f6211cc075c03504c501e601a80791f163ddc3cd8263006a01e474b8f7701d61eb47c381450331051e7bb8f8b028e3d1a0ccc27d095d03ae01a80791d2e153c7c58f770f36245c3544079806a01e413180690dbe2c92034c92f00d23eb203cc079006a09f203cc0eb00f2067401a81e5033103ae0758078833b01e401a800101663eb414a81e100a6012c6688edf033a0e1c61642959d4201e401a86c5181a3c9c0008a5d03aa06bc76f84b90796268a03cc03500f209f61c38a5c82870b544cb87b480f300d403c81e50285094e3da851f12c507960a084ae804b407c0128ac0828700d403c8a5d05aa0b3c05d877f000202cc7598e8f0d6e050c072802d12f23fb444388b106620b5c17182e51cfa3ad45c882171112094a0a1c03500f23acc52e82cf0a4e050c3d68eaf0f3a39f44ca821680f33a8452e838700f105967d686b71f5e1ed40a58eff0a660a8a03ccf53059e0b543018078829b3e841ce8fa480f300c47d680bb0efe01e402683ff0e363e9c4468faf056a1eb42408fa8828f00c442041439d1e1ed43588eb481df0b54026878680f33eb43bf861d004a03bc46d403580f2050c7bb814d02863e2c03c80350e22301428085391f0a051c36283e1049a30341be8f8f1e3e2ecc7bf41479f161ad438884d91eee1e6c7a3803f04fa12aa0a1c0790286051c0a6c1e50b25051e7d581e51951050e03c81e500f200d400082d5097a050c1398f690f3601543888c051eca051c0a4809b09363be433b82e3162201744dd41478e2214246ed804100ca05920a1cf53101e1c4426c85011f4e3eb435b803f180a3ea429484ab056a255c360883f0a223eba03cc00100f23ddc74b805703561b146068f1f01d60a52054c92904f609e475840698f063eba01ac00100d2050c7bb850b006a1ee42c98c81029e3b5c0ea80a91e3d00d628581431eee3e2c034877f000202cc2d080450d8a0f841af824d028e30341be8f8f1dae3c7c7bf814d006a1ef450b835d08210536091877f029a1eb44128efb08aa3e140568335007214bc60345a19f16000405982d5029e052420b8f8715e619dc29c83871a05142e0a18f7700d23a5c02b81ab0d8a303478f80010efe3e2c0a3829488233e3c7c2848f0a5e23c20a3c6c5181a012c4d182bb01c236f41af837d1eea3e3c7bf87190d661ef4399895310ca1f542e59049091d050e0a181e500f1050e0348079028609cc16a859302923be417182d5029e3d9433b87b5142e3da400080b306ba3d8c29481470a16176463a41438002050c7d587b9190232a40a78edf03aa3c9c054c39110ea06e4054414383ca0b3c16a814f0f6a1ca47d48a1702863eb400080b306ba3e9c294814709360c3474685d908ca10420a3c0e11a05050e0a786771f5101e600081c701d6050c03c81c680d3051c03485a103ca3a5a2d0c1471eee01a40d5854f8d8a078428dcc0d1e3e0004025829583aa3b5a13ec2b512ae1ce20ccc6c51cea3acc3bf880f052a)) (q (ReplayFast.packedGroup 6 0x2cc00882711d2e002c14f8f89007a3b5c02a81390f720ce44599031139a3e1412f85b3155240d201ec05500770044005829f0096001c7c58f890d563a5c7bb879b04e21ee415d8f750e32185c77d80b702961a7c0728f850a4e1faa005c0071d2e3e2c7bb879b000202cc0088271053205040a34007800e0b540088297000e0b4c01e8011012e002c24d830b0cca204c00d85968017001c0a8800a80730c8422a82de8017001c16a801101d2002c01e821f0021006e33282b28017002c00382d30f62006c01c867f042d00e600382d500220a5c00587b90036149c3d8800705aa0b4c01e80010166180c0088271024e025c1e785c30cc6013401c86d10a760ce44588851010602fc32c86d3007611641708f0281070c344da808305c636c473e8ec7070a00bc434877a81070174525404d824e3eb47508fab1dbe3bfc355802f015a034c83388588037001c169800b0f621ee416a803d0022006c55f85b9012e188c046401b8016001c16a800100220a5c00d403b94e229b440f8a72803702cc1388127003600e481a84d9067222cc0e7884b025a020c76389691dd9006e7d68ea11f563b7c0cc86ab005e40d426c894a8017046c003c03d000e006c0058031815600441e780e10691002e02f800a8037002c0088297002200f4005829d01562b7c00080b304e20b3c05d8097213a172c091809d029e006c7458ea88037006c19c8557116640ac11b8f6712d23be200dca4d0261002e00d800b02960044018829f0156048c00080b304e20aec0ce804d1f5a3eac7ca88971dfd002e00d80e1002200f401883c3012e0a7c055801b0246001c00080b304e20aec120800b1d52136409283391166073c09680f101de00ec043849a825b3acc75886ab100d04967d68ea11f563ea47ca86ab0bee251c058c9372001002e01e8007006202ac008829f05760f0c04b801b02460004059827103320ce445988b1039e24dc00580f10076126c0ab8087862e199415980798be61de201dcfdf1fb217dc7f140318036001c01e80110076126c14c807900d20b3c05d80df07920f3c0a5851f02460004059860304e2037401883390f0e22cc81580ea80f30b3c36f830d045d00c67d68f531d4200c402d84d9025e07cc61f816f04163c9c5fa8da9135d00ee00882990075013619c88b3115e41642ac80b100b6095409686811f3a01e4785403b8036048c01e8011012e038416781a7000202cc3018271010e127c3618ea909b200c40928729133a1c02018cfad1ea63a84018840b00b605da00dc007007a004400d80ab043d006e0088299000e00f4301801104e20b3c04b83cf07860f2406f801b009a147c01d86df101e17e43a641319ea629a47d3403b8cc601a401d8069000202cc40986710ffa20c416b8331116640ac82c80eb00b604b44b1404d834e0d2200dc2cf0176039400b80490262006c2df86650969006e0268271034e050c00d812482631a3c360836080370b3c39486df0036180c27541258f023ad475982db1d1d001e0088007024a053c14e87b8824b00f40088007000202cc02f87b90f62049414b8010824b01043bf8271059e02ec4e98097079e0f0c1e480df213a198c2d78543014230ec00f850f0bca0d4414a84e905c60cc4459902b20b20ffc252405f853a004201dcfad1ea63ebc38b803a800f0044138805f0a4e04943dc829f0b66150c02582bb0efe00040598007028a05b416c8f9d1f2e3e6c355803302822822092c01100be180c38286ff017f1814560405f8efe0004059801104e204943dc829f057602fc0918aa9029640d402f40bf8576012c07280b7017d0496008803d05320e1c30182cf0176025c0728665003623fa074c2990155031632a8385018a1dea03fc0e9036500f602a803d05aa004414b8011024a2aa4091803d05aa08b4169877f000202cc13881650f721ec42d985ad0e5240d40cc813100720c3c11e833911664164818884b03e2016c017807f035a0f4c1cd82570da61df20f8c0b31d660dbc75683f71a0e0de46504039826202cc2ab8339007222cc458884b10a207c404184e51fba36e478441f19d62220473e41319dda3bbc73a81311dd105761c183371cea091c7784125807a0b540088297007a05940ae82d30f620004092825f03e20d02092c2d30f6200047508edf04be049477f81f19536085a0e4c20b14510576008803d02ca057400081c90282097a0e4c0010efe0b4c3d887b905aa02cc73a8eb1110239f455f85b90ac6023427c836e82bb0b541698edf1d4200bc7d586d71f5a1aac3d887b90efe09c40e484d90b5205744a541c98efe000405990350ac6033c0cc4137826e3a820b2c03d02370044028c29905a900f63bf800101660044138803d02462aa40708051057640d40b287b90eaa053c02fc19d0332017c08d89691cf90596008829900a104b633c825480173acc74e8ead00161c6435a85290e69014601e8011039200f407080111552048c3bf8001016609c45f580510292052c043c143067222cc8159031109603ac02d893f08163d942408f6280a300f40708011059e035c3018051025a0264043814f0f6a1ca437f87050d4e203c153893d0fba1f040658883031904b65548beb02461dfc00080b304e204b43d68143067222cc815884b01d6016c49f840b1df23d947b185290f3903ae0758e8e8287) (ReplayFast.packedGroup 6 0x2fc02a8f771f5e012c7d580a9092a1e242af831b020e11ac23383c9079e0206563821d1432041202dc0130002003402f80ef04e20b2405a813701ea1e3c3a880e2805f004c006805b005e0004006801300aa03c416486cb04e23034040849504ee0c9405881d50439020613886cb181a1c4418d846b02b213ec00c83d507260e5c08a848f04f23ab474185cf1d6d00be000800d002603c41648f951f5e00bc02dc2990abd00be76f8ea1005e02bc7bb805b02461b2c1388711181a136479381af01021e5c42440f586563bc2071c055090a017c2dd855b01c604e407c40f1801a0a640098001001a03be164805f016a157c02f8137065a1d442dd855b027a038a074c1ab1d2d039619c80f9116641640728f8d1f3e3f7c16c842c81cb3d043e240e39de23b5c76e8e750e3a1cfa069c3cb179d02d61a38ea11dbe04ec7d440ab9dbe057476b4087a12e2c4a034c5510166117202bc0ab010d003602b804d059a01a405a80bf078605241e483cf0296003424a804b08c6088c0558677162206bc0588049043a06244de8af10209003602b804d059a01a405a80bf07920f0c1e781490936052c242827108ce0034055821d0cee0412006cfa91f0e3f64006878f01e102fe0ce831d092902d6026838700d102c678f82e51e7101a6058804d0026015c24a804b079e017c194834880bf01a402f40b18026013418d846f08ce015c1e18097079e0f2406f899d06ae40f426480ad133e2074414833d19b102b6576881f20a5027e04f80ab8f1a1e947d7409f9f52021e3c78fd880af004c2af8013059a005402b814f029200ec0ce831d010e19dc7d787a51911015e16680150082006c009804d0002019402b801b002a12f461e8687180a0234371803b0b8a36bc70b8e470afa080202bc3b907ae015a046c6870e22142483040878f1a19dc6444083962a081c5ce4071963225f2034c179104620a4553405fa12a2a7a02bc31d063611bc1dc80b70e5a046428484f70b4a0d2a026c01300a9012e7bb8f9505e23eba01dcfa9032a3e1a00dc5931eee32a47d54015838e015c7bb40138e920002003c067036e0f140de8c4080030004003828b000e006c4078001007636f4009801504d6099c34a83af0752145c15b403b800e01341c5801b8002203c00382d3051623d2000c001000e0b3c00d804b00d1006e167804d0002001c02586db00be00ec00d405f84c60144010849b060a171a028c6e516490136000805480971bac184822e807f027c42e401b812e170c332801b098600f632288128077097411383070946025c332880f10261f6c5a1402585be098c0bc832310b9008605a8f531d420a0c7d54001804a0084003800105160b3c14987b90b5a1082012c007004a0a2c000c00700420004352849a804b001c01086eb00020b5416783090686184c01287b90076025c1e185c304de253429e8545096d00ee18486eb04d625342d38420804b1eb41498309088a253419f84208043001c3d887b50dca009414786c50316001c3d8800100421ec401286c5000e0a3c37287b500020b4c4d183bd08121c3c2d7894c804b1ec40008007059e00861f3849a803b3d4c7508fa7004203d2000c03b003a1ee40038025000216b4210803e800300743dc8007004a013421085a90ade169c025882b007600040598051051a0aec01e4051800e00941a1803b0dd60b54309894d176209bc31d8665078e0edc1da8628809b001c01f803a809700ec0128007061200fe14582ce8077001c01283a1003a1ee43758001016600ec16983090842124c2d6803c807700743dc8007004a1bac01d8309084209ac2d385ad129900ee167804b03c20b3a010cfa709ca3eaa00ec01d0526001a00ec0250f5a000405980070742007416988ab02a600f200ec0250f5a001c3758227003a0c2421084451fca008431e85f4803b001c01283a10f5a1bac01d849302ae001c01d84450042007401286eb059e012c80f8227125500ee16789a3203e001c01282270a8e1f644074025800e1ec43da86e5004a0b5414786c50316001c16982d5051e154c00080b3007600f6093855080770a3c28380451759009600387b105261ec480f87b5004a16d43508006804b001c3d88293004900c62298d1c804b00c4003800101661ec43da855310be0092018c0070f621ed437282cf051e1b140c587b1000e0b3c147804b0606000c11386e50d8a11c43da803101c61c7a018c7b1000e1ed442f80010166009603f855080230bf4319400b9b7a014c1ee40078022002c16a8297000e0044012800b00a23e247c58f771dae1e6c00080b304e23a5c09c8097067222cc81889cd1f0a203c2ee854a801700440058297000e00ec01e880f1f163e24355800b004a3ddc3cd80010166004413882cf1e8e00c405d909d024602744bc8163007d00f602f800b807600940038f8b1eee1e6c00080b3002209c4005829f1f120f3c355803d02460aec19c8f75016222c201ec79b069100ee0128007002200ec020805f0f72053c14b8271059e3d1c05d809701ca172c293854314d23e12012c011007a009414b82d4804b015401e8011004a1ee40a7829700e1009601e8041000e3e2c7bb879b000202cc008827105361c143848f470d6e009409180e112f212fc01fc03f1f090096008803d05361bfc012403d800e3e2c7bb879b0002)))) (q (q (q (ReplayFast.packedGroup 6 0x23ec70b4003801a000401c80810abe007402f802100d6016400a806700020e2c022831f175a01945e9846b0a0a000c3a8803f188101ae033830904760b341e2806a81030034148807f80021d2400e807f00bd01467208e190502377201fc64911a5008609382c9004100e6009803900020ab400640398526003200ec0130072000400e82c3001a18ac05480aa803b00e400082c301c20074164800d013a0c7c0288057010211ac23780f70abe0874010814f007e00640464081864e14b4010814f0cee020201cc0010e9200e202cc38b059900e601c8054807f02042be803a8073016401c801d001a00042af8495007e0af4028801180ae008424483af04ea004477f82811e110166006838b00b102067d48f6505023f5202cc039003a0034166831f08de05442a6804500ae36841e58090807300043a48055001a0004390849b0dd60c4c3ba40238166061a00ec0230072003414987b70b6a16cc148828b0efe09c4091800101020b0c348803f00b2007204fc443013e0286680881f19fd016645988af2056156402c82371fa63c1441a8f9680b33dac1798f4e8073008c00680010f56028200ec3331dfe3a8402c801c806740ac81880eb0072181c7b180330959008e000800d004618ac0548081058602ae01f8494802302ac7d780111f4902ae17582e71f9502a611387210dd61a3445a86a6814b0a2c00640a18522055a011c055013a003412e84a3000200341138022813b0034189849b00a90206006829102a1012e2c4859d1a1500ee2cf8d2f1a7e160c6a5402f808a0562011c48d1ff5006e0cd804b03c9003600d8013000200343908055004600bc4e385cd0ef21dd42ba85730d321a6c373803b0102025c3328c5d012e170c16684b7042d0206000801b00260154011802f001a271c2e687790aea1c843ba86990d361b9c01d897b00be016c14b82cd012e085c06085c30cca1d443ff80c3185500ee01d814905920a7a01dc0b7079e025c16485c3053e018c02080a10c460efa017c0230026015427a800c8047006c0528297015202940098055090a006c138800d00020f0c1e483cf012e170c332803b138e1de424a819d05861d440408123013a2ed4017856b09360e1406280230ef502062e18665138e1d4416187210eea1b9c374877900be00542df856b0c4613f440083750bc2200c0af86550396133201dc01300aa003404084ed059900be03c802f007502060098055003602a404b899d079e0f241e180a5001a00043a882c30632119c23780ab029e01e404040ab8cca02ac03c85bb0a6e15bc2df87710c4613f43f785e102be2002055c0ad207902a6052829d00350296009801b001a0004052829f0592049c0a8805e814b1c842e686df0ee61c2c03f810b00bd01e603c87a50f3e3eaa03ccfa90f423f52023c59b0b21006e009800d000224e402a855f0036011c36580a5057a02a4055849b049a0ef41be8317144201e2055c001001a24e4009855f00361b2c02a82c90152011c3a8824d181a055479e87a9022a294c247827b1f9e3cdc2e78fe08153000400689390026157c00d86cb008e011405282c900aa017c06984ff0d7900e67b382371f9d00be01783390aae22cc81582371e8e3d9c44f8ef8802b00e40558014814b006c0238045049500ee76f8ed700763bb204fc0b5094e272c2214039817e3b1a00aceff02563ea2006c001001a0af40268485002a015c009800d00020b0c06383c9079e0f0c04b89c5133a00e40528d7d2116024610e808d958e26f450c8b1080730004009804d018e00543a8829f011a024404e901507860f3c1e4801b00ae0034057803908aa125402e82ab010102360008013009a031c00a8751012e267402b83c3138a0f2414f800d0586121402f809f018202946be8c2b092a11a404686890705029600d82d705560c2c1ab80a9014a3b5c773839d1dc902a60a68f76813f00040268015001a0b0c2428057013e02a2063c0150036004c2af40bf9dbe04d477540b58ac61d9441088271a8102be7bb8f531f5e3bfc0ed8fa6814b0cc4459902b014a168c7a38f61092e3d6a052cfdf1f123f1c7dd86dd073a07f204fc13d01d900de01b8a1c8047200c011403b913e3b1a01bc56d018d0056000800d057a005414e80010ea20004006801500260b0c5798c05013e157c31f80a5007614ac289402f9ea600bc77f8fa7006e08dc4298db6815704fc0948f0681533b7c7788ed7014a136c76340a59dbe3b5c1398ed2802b000400687230452013400980150abe025c2e1899d0cca02940548751015602bc058c49b05f60542057c0290e0216da055c6650b860004391805f0b76049c17d849a8153016c0ac805e814b0004161800c811b3ddc7d782f91f49016e02d808d1f5213cc757408d827604fc750405b9dbe13cc73a40578162015a025c2150425011e05480af1eed00be7d3852b1f510036025800d005e011400980010d96015405f806305920a5c1268c0d1152157c1e580a5072e011c08a8a53091e02c413d83b30439015e7d787891f55012e0178013001a0a6c388850107c2000c6028001008a1b2c02a80bf01a6026c24d824d181a1ea408a8169011a079c5638a1914a6015c58889bb043900be0178013001a000402a848500b6048c02582c9015602c63c787a11fbd02ae05780e5015502be05480e88097) (ReplayFast.packedGroup 6 0x15c2288b2c815302a404b86651762039e0688ba31736208c5cf40d18c8e2e7440e8b98818f0f3c55a40a9812e19943ff8ae1018e02a444a84691159031e05483cf012e19943ff8ae103e6021a057c423055624ec20281cd06a102a604b86650ffe2b841e7810280a303843a585b306e235e420b8d6720c6014204fc7670f6900e6107802903f2000c01c4029870e00a201cca55103e295a014c1f90052000c5fe881f17f500a60fc882910462ffc001c20f018e000c01c80ff024202cc05780a90052027a063c20f000600e407f8121016602a4059812101fe000c0578d230c36031c08f8d17194e2a34058895f0fa21b342018919201a039c666890b12ea40443788fef1a12116c28a84c501a23402063c003007203fc09080b3015200a4059812101fe000c057811f13f203bc54640af807203fc076409f93f2031a02dc03901fe02cc671803901fe02cc05740038166048407f8039103e000c1078ce500d21a144fa80ac8007083c40f8121007203fc05980ed0006189c02d8527163601a434289f508062704099830080b7207c09080ff01662c6c0348d070d0a27d420189c102661d1c09b4003824203fc01c80ed103e196c059805b0a4e01a40508d15013e1b344e08ac90b2a039c00180b121362a5c4b8890c80b704e407f80b300b6048401c80ed0ffe207c32d873b00d2028468386cd13822b244a48caf01ce000c05887cb06da162c263817510ee159a09cc81f01fe02cc58d40ed81662942063ca8d015b072c0cf871308063a5413280fd0056026455e83d08153339c5648a8c807303fc059803913ea207c4fc403981fe02b409080ff007222441ed811f0e920db420a80010d0a199431285c30386067c33a865b01661c4c03080cd1d2a028405880a9092202d44bf80fd02d6040413281510ca2194c06482bf03ba21c448581110ea61ec43979061127902a63a48675015218d40708417018e03b4126810b05a100e61078038826f2aa41e8403981fe0f6c01c811f0e92070c090865b01660db44e58069082a05d426080cd016a02c42c2812d0142086c2da898301921ed4073891503b904b654b85bd12a1047e07f80548073083c09080ff086600e408f87490db60f6c03483c11931047e41480ff023d00e610780ff08660484059803900aa1d244fb8a8b0db6219c09940398166048407f812d0866067c09b87490cfa27dc5458d0719fe1b6c3e581e900720d54073891912ee343209bc43301fe02cc5458d151a0e33fc09080ff043200040cf81d703b214c44a08d51123e042448481e90a4214d2096ca8b15320152030ca7902fa026c2da87a3033e3a5431287130a921824213806108920ebc0964133813629e4313819f0e260f340c0817b078204b4030407587da0b52030c02b00c201d2092c749101e1b6c3a2810b03d103fe0908889041e04941e580ff026604d620a8431000104ce541881f150904961c38124825711bc00e40c3818632fa092c121025622242188125197d04c620a8000825f0b24628880e825b19d43c8864d17ad04ae1e58120824b0004061c4150186208c4148cf88217165c2c68c9f143a1d6a07fca7d103e29ea03cc0ff104601e207fc20b02160492066c5ad019a182c0d280fe819b042438980cc825326246d2412184160482093c74901c21552090c121024b02cc091cb01103e2c0a090c10302420e1c03f41218416042c107881f145d046e3c583e30f61042e1c3810280b311bc84280591a51040e105807081f3197427740f784fa157a075c14f03c5011e075853e8077011c01d40d18c4e034207ac643087900ce08a803281e310cc3a040ef88661eca076c6050c6103ae302819081d317243bb40e5945a28aa071c6c1117d034e2128a20818f128446140c588661d445de8a22818733dc40f8cf4817f114c01b40b19a1e207c68640af90523392056c20f00d102ae4c389be8107020c55040a98e9603842d985d6814b111c5fb409d999602cc5b1409393222bda048cb3301662f9a036c0dd00d90206040808d83f2080c52340819666083c52b407f80fe082c10a8a4680ff2aec03cc20f146101b62da809280d72f8c0598b2c80cf07e44ff40658dea01f4144405b8c22106202cc6410bfa0e3a02bc48b042a082c5194051842e0b4200dc01b039228f2026c1c516d100561f28014807f1f942c740399a0e33fc0ff8d14806f1fe41f7403397c202cc595402583822f62010c021108a20ca010c141026604f47364015802a08d46664015869a005200ec4dd13dd00561978bd08027041c0a8401187620f4a006c4070afd000e2438c70800300043a4800d0022000c02a88a109350046006829100021d2402a800d002200541e782930002004c02b8348802b015400180150296048c0088001014a09c4006806d090a0a4c1e1809700f209bc2e586ef020600cc45983391ea607dc3838fa6802b01540018001002202941668d7d001a00541a281cb0ffe1d44128805f00b600dc04b401580aa000c0068001014a0b3406080111afa1c8c036908b0242025c2e1866501620562008c04d001a000c188849a8007003403f806700060074000808109261114375874900ae157c0128495057a0042009c72111b9000e00080030e920152003c3b50eb1000e00980810072007400680010abe017c010806700060b245e38051000e)) (q (ReplayFast.packedGroup 6 0x33ca01dc03b0262263a01dc13100cd00a651c80aa8027006407b8029007200641c38431002e01146b18cf11abe1fe401d83cb077a335c3f48ac7089e004c4c4881b0eae1ab464540139626065c5058a0d10d621cc6228c8b00b204ac08a84df00250116014803900320e1c218801700b60174022805f077a4104000905700de1ab424d81970c42125421a824f074a233446588bd10e60b0444c895512e6262403287f9103a26fc40d8d4b0ea6042462f8d2f00fa19aa032c24f1ac21bcc192843f00ca0a1c3e58d33045a203c41780c50e62216c6a18d4f0896161c3d3405f80e20002009c0dd02e22edc009405d870e10c400b83cb00e9016e014803900320e1c02d881500320e1c0f9806e80b700e400c838708620f2c0008071008b00a400c8387002e0172014c019005200e201dc131197500e600c838701cd006600c803b0072011402d805f078629fa02fc017184e307c1de81351829016e02d80458072006402f8b3b07862d8a01cc03b002e00e403c843100fe011406f407f803200ec01c8079040e297a03cc05b007300ec0cb80390032005c02f8b3b16d626a44d3809701be2e6c3f384310e9219944078ae1173a1f6c3fa8b43089e40bc37f807880bf017c01d40798f6221cc094405f835a01fc10a80808077006400b84310076016c03c80df079e017a03ccacd184e0f2c041405b81fe016c1e7805680b703fc00c89d68077006401d80c7167500ee01d83cf11362ae201dcb3f103e2d0201cc03901be00ec218801701ce082c022c131132100e601d80190072081c2ed40398076006401c403b803200ec02283c907962b3c03c8acc808b005c00c803b0862011406f83cf00b6017e0988af680b7016c02b4045803200ec2188019002e011402f820f010704c460a405f984e016c0fc8baa808b297c02d89d6807700ec1e78ab9156a20a455b403b84422cea01cc1ad0ba5006600c83cb0862005c01d80450e9203c433e87cb07261f7c3ec907720e2045426f8039017629243d886f10106017c32b900d12ea2f54043c7e50fe5017e378865f00720f2c3e583bd0bce2c4c48881d70001011601d8019008a081c02f4045879601ba01dc019077a0f2c218801701ce1d24078867d0f960e4c3ef87d920ee41c426f80bb14921ec4378803b008a020402b82150d5a2e6c5b18b4b210e1fcc45c8c44810319bc5224045956a207c55c403b80fe2e7200cc019007610c4022801719e203fc1764045826217c465d403b807600642188017008a000c0008093082a044a01dc019086209c400b803b0e920e7c40786db0e8a01140cf81e90d5a042a022c4310032020400084150a46207c5e581f50089020600b89fc807700ec001807580020174038c415198101768378cf2807700040618cc1082a41bc01d40458002105453b403b97be0234679401984e200641ea8431007611b424d403b80ae00661e2843104e2005c01d82d7093610d402e801901ce1d244078745054201145968b6317362d5c5ce81c520fe0cf43fc88c711920fc2022c103103e020201dc3c5086209c400b849b207e120c0cf812501cd006651d8b6a802f005c8458019003f0e1c0384019802e0e1c054855f002e0e1c05480190e220f141e5803b08462254233801f025e36f44838045000201d4073401f95361c44043822704d2122413387910dda1a2c34b86990702007c0d086190fc218941b1408795361c443ff83e90cf606e40478085037a06dc59b8095010e1f843328490810f023c345874f0fde204c3a280d10c7618f40a4814f010e1f2204ac6a30f82035453786bf14cd00ee01d8895002e0e1c234807080772254211880f08ca119c00b838701520f2c00c8711012a157c01d812f17a6011400080e503b2039a04ac423101e289409082c301a500ee00b83870152006438887ff08461584115886d0c72203c417846513b219ec0dc8085037a06dc59b803b01a629bc15888f2807719ec1fe82cd02922b540a78353085e00ec7fd40878af215ec268822e80772c5c01d407583b2075c65a8ecd050a39ba00bc01707962254234805680e3039c03781f3007222b2037c071010d005e00b840301dd005e3ff8423002e119c80580af0ac1005e3ff80a9084601bc4ca874915c22acc03a801706a224942348423015201bc4ca8749156601d45c8809513ad01d66de8074812b1ffc0378ae1084626543a48ab30cca02a41ea87450562029c000811b012a06d4052812f004204dc0ec81d714b5029608a87cb1612038c01c80a5208203b2071c11f0266421c40f80ec812b1ffc0378ae1084626543a48ab30cca02a41ea87450562029c000811b022e41dc0688021120e3ae404a869701c603940ec813789c2047a08bc12f1fd6187433d80950c02038a053d09d014e41da037c0a900de0f5444489d680df02a4037888907a903464078dbd05a901be21180a901a2009c08b8a9b17221e44615806f023a19cc1ea813b0e2204dc09c413b8c4e056c63e8cad133a233c33d413998562e4438885bf0cf6134c6de882e826f1a3444540d184da034401c805f03ea22b2068c0d1023d04ce0408b9c822f009c08b412184d2099c34b801f06b1047e5cd8103948a080c59840ef878a015a076c6150fe625cc45e80ed07e62f2c62a8457192903b65b18b2d0bda2d2a02bc05702e626d40fd8ab480af) (ReplayFast.packedGroup 6 0x43a0a2c81f0121050e2d582d081b701f423d847d00f2036a0a0c4370166000c0858d1d089e020a07fc64110ad03b60768f6e81cb1f5c3ed807e80e701cc07f80e504f6050207fc0ff050209cc0a14127824e0eea027c04f05a1014e0cf81070e26014c0a84031887231bc0188ce0806700cc0118d7282873c847c0836b1f2505067b98f1b06d63d7209dc08d101900360018083027601bc0458003020a1884402880900fa1f2c02a8d1d0ff21f9404383f312e6003434187d709e2028c1c48453137e206c68587531d76006a09dc0030106070c037808b02de04143108805101210cc03e840f0f960f6402a8d1d053a1bfc3f2808707e625cc4ba800d11a20b1c04b810301920b44150813a8207103c0ee801b0cc218d405a408b9562000c57f404d8b861f34312817d030602948308103047e16d40454025809a070c012404d809a2c9a09ec13d0f6904fe22e8023054904f610b8154827702fc15783888247048c57f40cb82ea3442055c7db0fae00e403f407980260374059842b10120e5403e87cb02d6015452880e90272346c09d806b08ee06a403c83c704b2032c26e8a1b0fb61f5c05582af0aed01e60b5807d0856037409c8055016629443e580e91a3604ec0358d1d0fca24744838a5d0372030c03c89b71a220c1c32f8b09122104ee0598d1d0ff2070c404880500de103c03e843b03e62bfc1e3890700f20a8415783ef11aa10744af8d110072025a03cc80900f103a60598a5101d204e600180e381c6207c0fc809081d302cc037840f1996347453a833d06ed038e00180b3133501e603c82d081bb004c22e402182a200840344079872a01f4402880901ba1ec43da807901c6052c07481391239038e071831d05260f4209cc07d01d20f4407180391852368c04b40e98f621bfc1498097063a368c6144079901203743d886c10f6a20141c68395019627945018aaf0c0205840748feb0bfe1e642d786750e1e04641e3829300f103a6433814b01c61d0c03c40dd90162024402838d072a01f43b6876f0ed2025c06589e5155e06e40dd816108560b1407483d10b62002402885250caa297439b8381062a0372074c76d078e1efc074813908fa0c5c43041399b020022074c76f0eda1dfc4338aa9002a11f40748ddf1af6395470d86b7023504de1038550826b1dfc02a404b816a01a42c4859d009635344108d4e8143028467e4133821a0de422e40638e521c84167402b80c600aa098c9cb0bde0432097c013003504ae1bf8be88253004c1b6412790fa183a092c4b1109e159425987d70a3a01fa090c013193102b644480ac823f16cc093400b8026002a03ac22900e900d614e8034823709fc449411796f2346c082899a822b17ec6cf411390c2002207ac7b901ea1ec2087c175021b272c68840758dbe01d2085cccb00062d82084ca89000628f2082cd1b00062de2081c6c113cd0406009800880e701cc07fc0ff1e4a0da479540ff86ce0dca02cc43306f6137402c835881fb0eac3e0816706f607aa07dc2e91c3503e600983d281c7038c18f40f780260632077c43307a103b67e083691fcd039e0118d0a81cb3d34787836b1e89038e1d7831c80f301e423e832080f30c741fa832080df10cc03c801301c6077c03740e381c6000c072882d016610cc5ad406f886601ba072c43300262d4a071c013086626045e440af883e02cc20d408399c202cc5b540538c5a020a017c01300aa105c017866306e240cc6c780fb020208941b880530056038c831402f820e0394017874b0ad20dc4070851d20c610cc1698c9f069e05fc54c402f8b66089408080af01f600bc01540e581f6040411280e50e9616cc3dc83e10c690396121802b01c70e441be8882803b11dc00e40df802614b206ec7ad02ad01d6394807e807701d401d40db80ea061206cc07501b5035603a810e815b01d4056401d80ea0072069c0750411034603a80fc818f01d411c40c580ea3622061c075021902f603a8428817701d457240af80ea0362055c075140902a603a8548814f01d43ee40a580ea02f2051c0751b55022e03a808a812f01d449e409580ea3672049c07505ed023e03a887a811b01d45a1408380ea23ca040c0750e7901fe03a86a6805701d4015401b8336006c109405789ba015a03ec013074501ee1d3888280df01bc05989e880df01bc590407980f2004c651407981662d5a03ac0130d7501ce7a88f5906d63c42038cd0301662e12003c073000d01be1028b5280b3100c1ad403d97ca096c5bc40398c4a170c0d188910cca0f141e3803900b24184118803d0bc606e433d8a5c807b068c2e186250fda016430786e920c20f1401e880900cd01664488665078e00e41e2803d0d361a6434b869500b6189433a8059101201bc03886df14ba015439b8d9d037225fc6bc800880e30fa452e406f8dd61b94033c7b100a901664488665078e00e41e285e30372016452e403d80be199401e805b0b8618940d18c170fda183c26a805f0d361a64332806705aa0b3c05d802b02fa25fc07083c7014625aa033c8910cca01961e3803880bf1d2402ec01300a9016e33281a31319016623a8380808b2774334403b8c9619148308b4280731894831892717822f0a00cc6f7002f01ec07c401380320e1c00983cf01be0f241e18017086200e401d80030002041420a8cf1103a))) (q (q (ReplayFast.packedGroup 6 0x4c011845d000e0a92008c011002b005400286c5086601f43328d8d101a24b437f808c802b0014362843300fa2ee412586ff011a177a008c013001b008c0828007800a08b4037840f026500160098023003a10cc0028011000e25b4312810d001a1174215802500a20a92003c01d001a008c09a845d000a004401b806f078e017c215847d002a0b44003803d01d23ca47428f170f9e046a003c01d000a004403e8007003619943128805037e18944cc80a4803b0634006c02308ba01540028037086601f40018105003a0f641e981a90806020c02f81c305a201440868665001a01a440685e50d3e1fec3dc87b50c6e024a006c055086600741ec83d30806017c011845d000a004401b807d01fa003444186f1001e08440a180c4803b008c082845d00060014008806f033e06fc312806100b6043452e87d1078e10ac074401b800a01bc22e8023000e05bc2f18122800f043c037400580be004c002800900460414002845d085629440e1805502d601f40078051021a199400380ef01d21bfc38287cb0275001e011845d085629440e1810500a20434332803705a20124064800500aa003c0b5801100fa103c0d4801d000e261c16381dd020619840dd83c7007202d441d80c70e1d001e0118a5108ba000c68e87f9020a1f9402a8389006226fc40d8d0b0ea640143da85a71fd5001622e8023085629440e1805502d600dc20782d10192038405a866103ba21c43418005020a013c0018d1d0fca03345658d0b137e0e22002c42b006e015416880d703a203841c6800508ba008c52881c302d60044219807d00de06340da81bb054a0144019866501a2006c40683750ff62fa400383c7155203a400a847d17d61fc40764007802201f40778a5d0072001c04686c30cf5006e332803700aa0b4406b80e1000a10ac22e816b00fa1f2c402824901d228741e3804d01e9001621581350022277c03c8389028e00146bd8e551bbe1adc08d80fa802300440dc801b00be00aa00dc01100fa010c00d8499011e06e400f401b8022010c0dc84330036126402b8188803700440dc801a80230164009803700222024168804100aa10cc070802b001219d401d800f05ea022420086c1006a1c3a02cc013006e004440482d10082015456f802b00b202e40894059829e1ee404c809b142e0f7a015c03705a2015421983d9053a1ee40a7801a8023004c0158011001100ae02f80370f86015421587b9142e008c22e8011053a0d7403340118856017c01b82d100e610cc07f802b03da00440f4402b806e017c168807d029200ac44180590f8e0192039c07d035203fc03481eb00f600aa034c0ff03d1019e3d48025021a014409f40658866220c4ed8dbf0bbd018668e87e500de18943138cfd021a1bdc1f94011833e004202dc06f0166000c065404f886620e402f801300fa0f4c0dd812101fe058406d80a9006e10cc557804f031d00ae02080b7005500ee020807d01fa220c06c80b915be2182007c01b0cea00dc219807d00de008c02f842b0f621ee422e810514a21d4c00181c31a3a0fec04e83c714ba014408685c30cca1894032805b05a200ec007867b01d606e443087cd0a8602e201dc7690075014602f803700de103c1bc8193045a0324168403b8186038a01bc42b011601440cf803b0116008c0098051020a11740018d1d0fca10cc01b819f00aa052c02f82bf00fa01bc37883f307a204343328625007220ec046870f01a6025c09280611a160abc39480b500d20e24067875d06463b8a028c08b0046004c22e80550856017c0378433017e01dc0dc81bd00ce1bc403987b50b02141c0808051016a0214086817508c20282042c6650ba101ce033801300aa10ac02f82bf0f5a04f40044067817e022c0db81bd086600dc00983d100aa052c21582b900be019c3dc87290202026c04285ad09ae10841f4807308fe15040934073806e052c15c80670026015402f87b9020216b421083e9011610ac05f8433010a026c26b8729036e06f40dc83d10046117403e806f061a049c3f183ad00e602ac086813f027231e41f940bf88560afc00980bf00ce085c01040bf80260154045842b00be0afc219807d0042030410b87b5021602fc10d85a90e061bf408c811d011a280c1578096817f022c08581bb0856004c15f8021017e10cc01b83d103461bc422e802300de280454a812b193e0c2c03c83bb0fc61fb417f8375021a0fcc152410b8026015402f842b057e008410b87b5017e10cc01b808b07a2008c528845d00de25b43128503021a2a5464f830b022a0cec46082a481c702ac2f140bf802600dc15f8553004100de0118036807704dc033403781c6022c0098105033e10ac02f82a100fa01bc207805508ba294400181c31a3a02fc0a0810b006e409485483fb11aa17ac0868753126a199431280670d8e00ec378880d0f96021a071c08b0856004c150806f081e008c52880e300d6346c1f583c70139038e00980e301b9052e0098a5c826f085c0f7830d11b102fe1e3808b81ee10ac15c805f002601bc05f845d0046000c0458a511a3a40a404e85b101fe00343788067042e26da05fc42b0b1a004c07b82a1081e015422e80230712000c082808b14a200c468e81c30ff21f9405f88c9130e26fc40d8d0b0ea627b409b406780be004c03341478cea11fa087c45d0046) (ReplayFast.packedGroup 5 0x25448740198fca00243e5801100ba010401e80bd003200ca00bc23d0035004e02c805d0002037420a8129000e01440118039005e1f94078803500a600ec3a480090f96004434a800d0092081c0208013007a02f401981ff123e24044b083cd0295001e02e874900121f64078802f004600ec0088547000e0abc267400780ba1d24004802f004600ec07887d90146001c0a58001006a014c30a80dd0cbe1f2c04a801700660124005803d12b223f480681d70ba9001e3a4823d0dfe001c0534059841e037200bc6f1012a005c01940418a321d744df80f31d2100ee01d881f0081001e157800680af100c0804055820201540598a41105a00ba009c0130245012e009804a80ab004c0844053802604c2028c01309cd013e00980b0809b004c0484049802602d2023c0130711011600984428087004c5284041802627c201ec0131a1500ee00989f88073004c68e40318026332a012c01320b5007e009812900fa00040eb8415004a020c00f8c13159200c468e8d0b0eba004c201809d0fd22b24685802f015a207468883f301be2a5c3788749190200ca00fc0130252000420a80250106075c293801f006600bc30f805d0e922acc5d887cb0cca34444a0812d201a244c4ba85ad0f7234743788086803f004c0948415003e020a012c00303f200e200fc05d0136189c2da8749176201b43dc81571552199426589fb0606007c01240398026051401740358026008c22e803514a210540d88128806f01743a48026802318f43278010805f008c0174035841a0172019c02300260282018c01318de000c5a34025804a2ab2007cd05001d00be0098116800b0014031402b800a047a013c0050db5009600280268043001433f401f800a18ba00ec0050975006e0028830802b001480f4011800a204a007c005081900360028667011a00343ec8810801b001404680811285002e0028046801300144074001800a0002003c2cf000b017402f80090866001400383e10f72004c011845d001e0034001805b005e16d42d6800a801310cc002800707c21ee400980090b5a0042005c0131a1633f4038812d1a21001e00587b10f7200141628013000e00542b88020802b003400980090023004c215845d00461ec43a987b90b6a3fbc05a82a50046294422e8011103e1ae2008c06b01ce347421d8cfd0ff21f94503400d80261994011842b14a211743d887530f720014162843300fa0414001800f1a3a00bc2da85ad0ff21f9405a903519fa342c088889d131626fc40d84e7086a1db43b48053020e314c07280448017002c003c013001a001a005c011000a0a643eb800b000900460088015000f)) (q (ReplayFast.packedGroup 4 0x140ec81d30046000c01c85c1088200ec1ed877f06be02bc4718843000e02ec01e85191ffa0aa45d384a90fee1cca003c00b07b600041af80af11be40ac02e803500a60084024802f0c2a03740eb8ab30f9641ac48c890b176218f401b80050046000c01c803b00aa0404097800710c22af40238bc5007a02f406a8033003a01140168245030216641198f18800b160400080dd03ae00bc011800300721f9402e803500a6002c01084410e921ee400286f115c604a2002c02700121604011802f00760174000803500161ffc07887d90f6a285c3dc807f00ea003c0024003804600bc00180dc8017008c005858100ba1d24021800d002a1ee2006c58100ba1d240088009000200bc06e803b082a04a43ec800d00263b3c04f807e8027004c025400d8e92285c006400b805e01743a4800900020374011804300761054094800b00aa004c2d68a170f6a1d9c053401380ba00ac02487490012000406e841502521f64078803500a600bc011803b0f96004c02380a30a8e1bc43da85b50066117c027803c802703740e1805d000200d40298023005e004c001c81f000600940264013807200f43f287f90051002e02e87490012000406e80230086105409487d9006a014c017803b00b200e400380510026005c0a580190092002c01e803f0066) (q (ReplayFast.packedGroup 2 0x840248001005e0374011803500a61854001803903ae00143a4803715661f2c8358919201a242c4ba800700aa040409780570d262184018804720222f143788abf0079001e02e800b000e008402480dd0046007c07b840301f1001e02e8001006a014c0058021009200bc30a80dd03ae2acc3e5906b1232) (ReplayFast.packedGroup 0 0x5d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31170 : (runProg 6 (evenMask 217) (s31170,get4 s31170 0) p31170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h64 h78 h86 h88 h92 h112 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u22 := (R u86 Z1095 86)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3150 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z785 16),(R Z4656 u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1507,Z5327,Z1507,Z1507⟩,⟨(R u107 Z2234 107),Z6392,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z163,Z3465,Z163,Z163⟩,⟨Z1002,(R Z4854 u112 112),Z1002,Z1002⟩,⟨(R Z1623 u127 127),(R Z5571 u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u49 Z2495 49),Z6753,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z331,Z3656,Z331,Z331⟩,⟨Z1173,(R Z5018 u124 124),Z1173,Z1173⟩,⟨Z1879,(R Z5760 u127 127),Z1879,Z1879⟩,⟨Z2664,Z7119,Z2664,Z2664⟩⟩,⟨⟨Z499,Z3875,Z499,Z499⟩,⟨(R u92 Z1337 92),(R (R Z5162 u78 78) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2049,Z6007,Z2049,Z2049⟩,⟨Z2841,Z7517,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3271 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4735,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1545 u22 22) u62 62),(R Z5360 u124 124),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,⟨(R u43 Z2252 43),(R Z6472 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z189,Z3522,Z189,Z189⟩,⟨Z1042,(R (R Z4897 u112 112) u127 127),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5609,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6820 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z352,Z3713,Z352,Z352⟩,⟨(R Z1199 u88 88),(R Z5060 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1930 109),(R Z5785 u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z7210,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4124 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1382 u28 28),(R (R Z5189 u78 78) u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2067,Z6092,Z2067,Z2067⟩,⟨(R u64 Z2858 64),(R Z7634 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z922 86),(R (R Z4763 u78 78) u112 112),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1578,(R Z5402 u127 127),Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z6584,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3569,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1130 86),Z4926,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1781,(R Z5649 u127 127),Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z6871,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3773,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1260,(R (R Z5087 u78 78) u127 127),Z1260,Z1260⟩,⟨Z1976,(R (R Z5829 u112 112) u124 124),Z1976,Z1976⟩,⟨(R u126 Z2771 126),Z7272,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4296 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1442 92),(R Z5230 u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6180,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),Z7707,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3415,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z979,Z4795,Z979,Z979⟩,⟨Z1596,(R Z5527 u112 112),Z1596,Z1596⟩,⟨(R u45 Z2338 45),Z6664,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u86 Z289 86),Z3602,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1153,Z4982,Z1153,Z1153⟩,⟨Z1849,(R Z5712 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z6977 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3823,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1312,(R Z5128 u78 78),Z1312,Z1312⟩,⟨Z2017,(R (R Z5865 u112 112) u127 127),Z2017,Z2017⟩,⟨Z2810,Z7453,Z2810,Z2810⟩⟩,⟨⟨(R u16 Z732 16),Z4455,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1471,Z5271,Z1471,Z1471⟩,⟨Z2203,Z6328,Z2203,Z2203⟩,⟨(R Z2996 u124 124),Z7789,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z3202 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z789 16),(R Z4696 u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1515,Z5333,Z1515,Z1515⟩,⟨(R u107 Z2238 107),Z6420,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z175,Z3491,Z175,Z175⟩,⟨(R Z1014 u28 28),(R Z4863 u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u16 Z1628 16),(R Z5577 u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2505 49),Z6762,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z335,Z3675,Z335,Z335⟩,⟨Z1187,(R Z5037 u112 112),Z1187,Z1187⟩,⟨Z1883,(R Z5767 u127 127),Z1883,Z1883⟩,⟨Z2673,Z7140,Z2673,Z2673⟩⟩,⟨⟨(R Z506 u78 78),Z3883,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1343,(R (R Z5169 u78 78) u124 124),Z1343,Z1343⟩,⟨Z2053,Z6020,Z2053,Z2053⟩,⟨(R u64 Z2845 64),Z7534,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3281 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4741,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 Z1552 126),(R Z5370 u124 124),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6488 u88 88),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z193,Z3539,Z193,Z193⟩,⟨(R Z1067 u22 22),(R Z4904 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1748,(R Z5620 u112 112),Z1748,Z1748⟩,⟨Z2522,Z6833,Z2522,Z2522⟩⟩,⟨⟨Z356,Z3719,Z356,Z356⟩,⟨Z1211,(R Z5066 u78 78),Z1211,Z1211⟩,⟨Z1955,Z5792,Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R Z7230 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4172 u78 78) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1388 92),Z5196,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2081,Z6120,Z2081,Z2081⟩,⟨Z2867,(R Z7654 u88 88),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z928 86),Z4768,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1582,(R (R Z5411 u112 112) u127 127),Z1582,Z1582⟩,⟨(R u109 Z2322 109),Z6592,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3575,Z247,Z247⟩,⟨(R u86 Z1140 86),(R Z4936 u127 127),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1807,(R Z5662 u127 127),Z1807,Z1807⟩,⟨(R u113 Z2554 113),Z6902,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z380,Z3795,Z380,Z380⟩,⟨Z1279,(R Z5108 u78 78),Z1279,Z1279⟩,⟨Z1986,(R Z5838 u112 112),Z1986,Z1986⟩,⟨(R u126 (R u86 Z2775 86) 126),Z7405,(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4312 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1450 92),Z5237,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6198,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,Z7772,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z984,Z4815,Z984,Z984⟩,⟨Z1601,(R Z5537 u112 112),Z1601,Z1601⟩,⟨Z2382,Z6692,Z2382,Z2382⟩⟩,⟨⟨Z304,Z3620,Z304,Z304⟩,⟨Z1157,(R Z4986 u112 112),Z1157,Z1157⟩,⟨Z1858,(R Z5720 u112 112),Z1858,Z1858⟩,⟨(R u113 Z2613 113),Z7002,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,Z3842,Z455,Z455⟩,⟨Z1316,(R Z5138 u78 78),Z1316,Z1316⟩,⟨Z2022,Z5960,Z2022,Z2022⟩,⟨Z2817,Z7457,Z2817,Z2817⟩⟩,⟨⟨(R Z772 u80 80),Z4516,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1481,(R Z5280 u112 112),Z1481,Z1481⟩,⟨(R u43 Z2212 43),Z6344,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3018 43),Z7818,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u126 Z3207 126) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z793 16),(R (R Z4706 u112 112) u127 127),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1520,(R Z5339 u127 127),Z1520,Z1520⟩,⟨(R u43 Z2243 43),Z6440,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z179,Z3498,Z179,Z179⟩,⟨(R u92 Z1023 92),(R Z4880 u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u16 Z1639 16),(R Z5583 u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2509 113),Z6787,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z343,Z3684,Z343,Z343⟩,⟨Z1191,(R Z5047 u112 112),Z1191,Z1191⟩,⟨Z1887,(R Z5774 u112 112),Z1887,Z1887⟩,⟨(R Z2679 u124 124),(R Z7190 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z511 u78 78),Z3988,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1347 92),(R (R Z5175 u78 78) u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2057,Z6044,Z2057,Z2057⟩,⟨Z2850,Z7552,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,(R Z4750 u127 127),Z899,Z899⟩,⟨(R u126 (R u86 Z1560 86) 126),Z5378,(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u45 Z2309 45),Z6520,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3546,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 Z1076 86),(R Z4911 u78 78),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1768,(R Z5631 u127 127),Z1768,Z1768⟩,⟨(R u49 Z2526 49),Z6851,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z360,Z3735,Z360,Z360⟩,⟨(R Z1223 u22 22),(R (R Z5070 u78 78) u124 124),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z1964,(R (R Z5808 u112 112) u124 124),Z1964,Z1964⟩,⟨Z2734,Z7246,Z2734,Z2734⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4180 u78 78) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1392 92),Z5204,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2088,Z6136,Z2088,Z2088⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7658 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z957,(R Z4779 u112 112),Z957,Z957⟩,⟨Z1586,Z5510,Z1586,Z1586⟩,⟨(R u109 Z2326 109),Z6608,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z268 u22 22),Z3589,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u86 Z1144 86) u88 88),(R Z4949 u124 124),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨(R u107 Z1827 107),(R Z5692 u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z6912,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3811,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1287,(R (R Z5114 u78 78) u127 127),Z1287,Z1287⟩,⟨Z1991,(R Z5847 u124 124),Z1991,Z1991⟩,⟨(R u126 (R u86 Z2780 86) 126),(R Z7423 u88 88),(R u126 (R u86 Z2780 86) 126),(R u126 (R u86 Z2780 86) 126)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4402 u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R u92 Z1461 92) u124 124),Z5248,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨Z2176,Z6220,Z2176,Z2176⟩,⟨Z2962,Z7778,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,(R Z4823 u124 124),Z989,Z989⟩,⟨Z1609,(R Z5548 u124 124),Z1609,Z1609⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6717,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z309,Z3637,Z309,Z309⟩,⟨Z1161,(R Z4997 u112 112),Z1161,Z1161⟩,⟨Z1866,(R (R Z5744 u112 112) u124 124),Z1866,Z1866⟩,⟨Z2628,Z7006,Z2628,Z2628⟩⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,⟨Z1326,(R (R Z5147 u78 78) u127 127),Z1326,Z1326⟩,⟨Z2032,Z5980,Z2032,Z2032⟩,⟨Z2832,Z7474,Z2832,Z2832⟩⟩,⟨⟨Z776,(R Z4570 u112 112),Z776,Z776⟩,⟨Z1492,Z5299,Z1492,Z1492⟩,⟨(R u43 Z2223 43),Z6360,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3220 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 Z797 16),(R Z4720 u127 127),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1540 u22 22),(R Z5349 u124 124),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u43 Z2247 43),(R Z6460 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z184,Z3512,Z184,Z184⟩,⟨(R u92 Z1030 92),(R Z4891 u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u92 Z1652 92),(R Z5603 u112 112),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2513 113),Z6800,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z348,Z3707,Z348,Z348⟩,⟨(R Z1195 u88 88),(R Z5053 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z1892 45),(R Z5779 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),Z7195,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z528 43),Z4072,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1353,(R (R Z5183 u78 78) u112 112),Z1353,Z1353⟩,⟨Z2062,Z6068,Z2062,Z2062⟩,⟨(R u64 Z2854 64),Z7599,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,(R Z4755 u78 78),Z907,Z907⟩,⟨Z1574,Z5393,Z1574,Z1574⟩,⟨(R u109 Z2313 109),Z6574,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3553,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1126 86),(R (R Z4918 u78 78) u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1775,(R Z5643 u112 112),Z1775,Z1775⟩,⟨(R u49 Z2530 49),Z6857,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z365,Z3756,Z365,Z365⟩,⟨(R Z1227 u22 22),(R Z5078 u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z1969,(R Z5823 u112 112),Z1969,Z1969⟩,⟨(R (R Z2760 u22 22) u62 62),Z7262,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4236 u112 112),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1397,Z5223,Z1397,Z1397⟩,⟨(R Z2097 u112 112),Z6152,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7682 u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z967,Z4789,Z967,Z967⟩,⟨Z1590,(R Z5518 u124 124),Z1590,Z1590⟩,⟨(R u45 Z2330 45),Z6624,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z277,Z3596,Z277,Z277⟩,⟨Z1149,(R Z4976 u124 124),Z1149,Z1149⟩,⟨Z1837,(R (R Z5701 u112 112) u127 127),Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z6954,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3817,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1304,(R Z5123 u78 78),Z1304,Z1304⟩,⟨Z1995,(R Z5857 u124 124),Z1995,Z1995⟩,⟨Z2797,(R Z7432 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z685 16),(R Z4412 u124 124),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R u92 Z1465 92) u124 124),Z5258,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨Z2197,Z6308,Z2197,Z2197⟩,⟨(R u126 Z2979 126),Z7784,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨Z159,Z3458,Z159,Z159⟩,⟨Z995,Z4834,Z995,Z995⟩,⟨Z1619,(R Z5565 u127 127),Z1619,Z1619⟩,⟨(R u49 Z2490 49),Z6726,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z326,Z3649,Z326,Z326⟩,⟨Z1166,(R Z5009 u124 124),Z1166,Z1166⟩,⟨Z1874,(R (R Z5751 u124 124) u127 127),Z1874,Z1874⟩,⟨Z2650,Z7073,Z2650,Z2650⟩⟩,⟨⟨Z484,Z3861,Z484,Z484⟩,⟨(R Z1333 u28 28),(R (R Z5154 u78 78) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2044,Z5996,Z2044,Z2044⟩,⟨(R Z2837 u127 127),(R Z7506 u88 88),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4586 u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1498,(R (R Z5306 u112 112) u127 127),Z1498,Z1498⟩,⟨(R u107 Z2228 107),Z6376,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3189 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z786 16),(R Z4664 u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1509,Z5328,Z1509,Z1509⟩,⟨(R u107 Z2235 107),Z6396,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z164,Z3472,Z164,Z164⟩,⟨Z1005,(R Z4856 u124 124),Z1005,Z1005⟩,⟨(R Z1624 u127 127),(R Z5572 u112 112),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u49 Z2496 49),Z6755,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z332,Z3671,Z332,Z332⟩,⟨Z1174,(R Z5020 u127 127),Z1174,Z1174⟩,⟨Z1880,(R Z5763 u112 112),Z1880,Z1880⟩,⟨Z2666,Z7137,Z2666,Z2666⟩⟩,⟨⟨Z500,Z3880,Z500,Z500⟩,⟨Z1340,(R (R Z5164 u78 78) u127 127),Z1340,Z1340⟩,⟨Z2050,Z6008,Z2050,Z2050⟩,⟨(R u64 Z2842 64),Z7531,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3272 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4737,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u86 Z1547 86),(R Z5362 u127 127),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u107 Z2270 107),(R Z6476 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z190,Z3524,Z190,Z190⟩,⟨(R Z1063 u22 22),(R Z4898 u124 124),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5612 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6823 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z353,Z3715,Z353,Z353⟩,⟨Z1207,(R Z5061 u78 78),Z1207,Z1207⟩,⟨(R u109 Z1931 109),(R (R Z5787 u124 124) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),Z7219,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4128 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1383 u28 28),(R (R (R Z5191 u78 78) u124 124) u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2072,Z6096,Z2072,Z2072⟩,⟨Z2859,(R Z7641 u88 88),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z923,(R Z4764 u78 78),Z923,Z923⟩,⟨Z1579,(R Z5403 u112 112),Z1579,Z1579⟩,⟨(R u109 Z2319 109),Z6586,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3570,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1131 86),Z4927,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1782,(R (R Z5651 u124 124) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z6872,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3774,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1275,(R Z5102 u78 78),Z1275,Z1275⟩,⟨Z1982,(R (R Z5831 u112 112) u127 127),Z1982,Z1982⟩,⟨Z2772,(R Z7399 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u45 Z628 45),Z4298,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1444 92),Z5231,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6184,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),Z7769,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R Z4796 u124 124),Z980,Z980⟩,⟨Z1597,(R Z5529 u124 124),Z1597,Z1597⟩,⟨(R u109 Z2360 109),Z6676,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u86 Z292 86),Z3604,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1154,Z4983,Z1154,Z1154⟩,⟨Z1850,Z5713,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z6979 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3825,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1313,(R (R Z5133 u78 78) u112 112),Z1313,Z1313⟩,⟨Z2018,(R (R (R Z5867 u112 112) u124 124) u127 127),Z2018,Z2018⟩,⟨Z2811,Z7454,Z2811,Z2811⟩⟩,⟨⟨Z750,(R Z4460 u124 124),Z750,Z750⟩,⟨Z1474,(R Z5272 u112 112),Z1474,Z1474⟩,⟨Z2204,Z6332,Z2204,Z2204⟩,⟨Z2999,Z7791,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 Z3203 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z790 16),(R (R Z4698 u112 112) u124 124),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1516,(R Z5335 u112 112),Z1516,Z1516⟩,⟨(R u107 Z2239 107),Z6424,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z176,Z3493,Z176,Z176⟩,⟨(R u92 Z1017 92),(R Z4865 u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u16 Z1633 16),(R (R Z5578 u112 112) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2506 113),Z6779,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z336,Z3680,Z336,Z336⟩,⟨Z1188,(R Z5042 u112 112),Z1188,Z1188⟩,⟨Z1884,(R Z5769 u112 112),Z1884,Z1884⟩,⟨(R Z2675 u124 124),Z7141,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),Z3884,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1344 92),(R (R Z5171 u78 78) u127 127),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2054,Z6024,Z2054,Z2054⟩,⟨Z2847,Z7535,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3282 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4746 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u86 Z1554 86) 126),(R Z5372 u127 127),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u45 Z2297 45),Z6500,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z194,Z3540,Z194,Z194⟩,⟨(R u86 Z1070 86),(R Z4905 u78 78),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1754,Z5621,Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z6848,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z357,Z3721,Z357,Z357⟩,⟨Z1218,(R Z5067 u78 78),Z1218,Z1218⟩,⟨Z1956,(R Z5797 u112 112),Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R Z7236 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z559,(R Z4176 u78 78),Z559,Z559⟩,⟨(R u92 Z1389 92),Z5197,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2082,(R Z6124 u88 88),Z2082,Z2082⟩,⟨Z2869,(R Z7655 u88 88),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,Z4770,Z933,Z933⟩,⟨Z1583,(R Z5412 u124 124),Z1583,Z1583⟩,⟨(R u109 Z2323 109),Z6594,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z249,Z3577,Z249,Z249⟩,⟨(R u86 Z1141 86),Z4941,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u107 Z1815 107),(R Z5667 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),Z6903,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,Z3799,Z383,Z383⟩,⟨Z1280,(R (R Z5110 u78 78) u112 112),Z1280,Z1280⟩,⟨Z1987,(R Z5843 u112 112),Z1987,Z1987⟩,⟨(R u86 Z2776 86),Z7406,(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨(R u109 Z660 109),Z4371,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1451 92),(R Z5242 u112 112),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2155,Z6204,Z2155,Z2155⟩,⟨Z2946,Z7773,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,Z4819,Z985,Z985⟩,⟨Z1603,(R Z5539 u124 124),Z1603,Z1603⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6696,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z306,Z3632,Z306,Z306⟩,⟨Z1158,Z4987,Z1158,Z1158⟩,⟨Z1859,(R Z5727 u112 112),Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z7003,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z3845,Z459,Z459⟩,⟨Z1317,(R (R Z5143 u78 78) u112 112),Z1317,Z1317⟩,⟨Z2025,Z5964,Z2025,Z2025⟩,⟨Z2819,Z7458,Z2819,Z2819⟩⟩,⟨⟨(R Z773 u80 80),(R Z4536 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1487,(R Z5287 u112 112),Z1487,Z1487⟩,⟨(R u43 Z2214 43),Z6352,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u126 Z3208 126) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z794 16),(R (R Z4707 u112 112) u127 127),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1522,Z5341,Z1522,Z1522⟩,⟨(R u43 Z2244 43),Z6444,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z180,Z3500,Z180,Z180⟩,⟨(R u92 Z1024 92),(R Z4882 u127 127),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u64 Z1640 64),(R (R Z5585 u124 124) u127 127),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2510 113),Z6788,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z344,Z3686,Z344,Z344⟩,⟨Z1192,(R (R Z5048 u112 112) u124 124),Z1192,Z1192⟩,⟨Z1888,Z5775,Z1888,Z1888⟩,⟨(R Z2680 u124 124),Z7191,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z512,(R Z4032 u112 112),Z512,Z512⟩,⟨(R u92 Z1348 92),(R (R Z5178 u78 78) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2058,Z6048,Z2058,Z2058⟩,⟨(R u64 Z2851 64),Z7559,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u22 22),(R Z4751 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u126 (R u86 Z1563 86) 126),(R Z5379 u124 124),(R u126 (R u86 Z1563 86) 126),(R u126 (R u86 Z1563 86) 126)⟩,⟨(R u45 Z2310 45),Z6524,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3547,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1077 86),(R Z4915 u78 78),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1771,(R Z5633 u112 112),Z1771,Z1771⟩,⟨(R u49 Z2527 49),Z6852,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3737,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1224 u22 22),(R (R Z5072 u78 78) u127 127),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z1965,(R (R Z5810 u112 112) u127 127),Z1965,Z1965⟩,⟨(R (R Z2756 u22 22) u62 62),Z7258,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z593,(R (R Z4186 u78 78) u127 127),Z593,Z593⟩,⟨(R u92 Z1393 92),(R Z5205 u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2091,Z6140,Z2091,Z2091⟩,⟨(R Z2889 u88 88),(R Z7673 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z958,Z4780,Z958,Z958⟩,⟨Z1587,Z5515,Z1587,Z1587⟩,⟨(R u109 Z2327 109),Z6612,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z270 u22 22),Z3591,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u86 Z1145 86) u88 88),Z4966,(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨(R u107 Z1828 107),(R Z5693 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,Z6937,Z2575,Z2575⟩⟩,⟨⟨(R Z402 u88 88),Z3813,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1299,(R Z5117 u78 78),Z1299,Z1299⟩,⟨Z1992,(R Z5853 u112 112),Z1992,Z1992⟩,⟨Z2787,(R Z7425 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z674 16),(R Z4403 u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R (R u92 Z1462 92) u124 124),Z5251,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2177,Z6296,Z2177,Z2177⟩,⟨(R Z2968 u62 62),Z7779,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,(R Z4825 u127 127),Z990,Z990⟩,⟨Z1610,(R Z5550 u127 127),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6719 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z310,Z3639,Z310,Z310⟩,⟨Z1162,(R Z4999 u124 124),Z1162,Z1162⟩,⟨Z1869,(R (R Z5746 u112 112) u127 127),Z1869,Z1869⟩,⟨Z2646,Z7042,Z2646,Z2646⟩⟩,⟨⟨Z475,Z3858,Z475,Z475⟩,⟨Z1327,(R Z5151 u78 78),Z1327,Z1327⟩,⟨Z2038,(R Z5984 u88 88),Z2038,Z2038⟩,⟨(R Z2834 u127 127),Z7481,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4572 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1493,(R Z5302 u127 127),Z1493,Z1493⟩,⟨(R u43 Z2224 43),Z6366,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3237,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 Z801 16),(R (R Z4728 u124 124) u127 127),(R u16 Z801 16),(R u16 Z801 16)⟩,⟨(R (R Z1541 u22 22) u62 62),(R Z5351 u127 127),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,⟨(R u43 Z2248 43),(R Z6464 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z185,Z3517,Z185,Z185⟩,⟨Z1031,(R Z4893 u127 127),Z1031,Z1031⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z5604,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2514 113),Z6801,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z349,Z3708,Z349,Z349⟩,⟨(R Z1196 u88 88),(R (R Z5055 u124 124) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1918 109),(R (R Z5780 u112 112) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2693 49),Z7197,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4104 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,(R (R (R Z5184 u78 78) u112 112) u124 124),Z1360,Z1360⟩,⟨Z2063,Z6076,Z2063,Z2063⟩,⟨(R u64 Z2855 64),Z7600,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z908 u22 22),(R Z4757 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1575,(R Z5396 u127 127),Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z6576,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3557,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1127 86),(R (R Z4920 u78 78) u127 127),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1778,(R (R Z5644 u112 112) u124 124),Z1778,Z1778⟩,⟨(R u49 Z2531 49),Z6863,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z366,Z3763,Z366,Z366⟩,⟨Z1254,(R (R Z5083 u78 78) u112 112),Z1254,Z1254⟩,⟨Z1970,(R Z5825 u124 124),Z1970,Z1970⟩,⟨Z2763,Z7263,Z2763,Z2763⟩⟩,⟨⟨(R u92 Z607 92),(R Z4244 u124 124),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1412,Z5224,Z1412,Z1412⟩,⟨(R Z2099 u112 112),Z6156,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2893,Z7700,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z968,Z4791,Z968,Z968⟩,⟨Z1591,(R Z5520 u127 127),Z1591,Z1591⟩,⟨(R u45 Z2333 45),Z6640,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u86 Z283 86),Z3598,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1150,(R Z4978 u127 127),Z1150,Z1150⟩,⟨Z1840,(R Z5702 u124 124),Z1840,Z1840⟩,⟨(R u49 Z2587 49),Z6956,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z3818,Z406,Z406⟩,⟨Z1305,(R (R Z5124 u78 78) u124 124),Z1305,Z1305⟩,⟨Z1996,(R Z5859 u127 127),Z1996,Z1996⟩,⟨Z2805,Z7435,Z2805,Z2805⟩⟩,⟨⟨Z688,(R Z4418 u127 127),Z688,Z688⟩,⟨Z1466,(R Z5263 u112 112),Z1466,Z1466⟩,⟨Z2199,Z6314,Z2199,Z2199⟩,⟨(R u126 Z2989 126),Z7785,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨Z160,Z3460,Z160,Z160⟩,⟨Z996,(R Z4835 u124 124),Z996,Z996⟩,⟨(R Z1620 u127 127),(R Z5567 u112 112),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u49 Z2491 49),(R Z6736 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z328,Z3652,Z328,Z328⟩,⟨Z1167,(R Z5011 u127 127),Z1167,Z1167⟩,⟨Z1875,Z5755,Z1875,Z1875⟩,⟨Z2651,Z7086,Z2651,Z2651⟩⟩,⟨⟨Z488,Z3864,Z488,Z488⟩,⟨(R u92 Z1334 92),(R (R Z5156 u78 78) u127 127),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2046,Z6000,Z2046,Z2046⟩,⟨(R Z2838 u127 127),(R Z7507 u88 88),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4588 u127 127),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1499,(R Z5307 u124 124),Z1499,Z1499⟩,⟨(R u107 Z2229 107),Z6380,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3191 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z787 16),(R Z4672 u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1513,Z5329,Z1513,Z1513⟩,⟨(R u107 Z2236 107),(R Z6404 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z172,Z3488,Z172,Z172⟩,⟨Z1008,(R Z4858 u127 127),Z1008,Z1008⟩,⟨Z1625,(R Z5574 u124 124),Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z6756,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z333,Z3672,Z333,Z333⟩,⟨Z1185,(R Z5024 u112 112),Z1185,Z1185⟩,⟨Z1881,Z5764,Z1881,Z1881⟩,⟨Z2667,Z7138,Z2667,Z2667⟩⟩,⟨⟨Z501,Z3881,Z501,Z501⟩,⟨Z1341,(R (R Z5167 u78 78) u112 112),Z1341,Z1341⟩,⟨Z2051,Z6012,Z2051,Z2051⟩,⟨Z2843,Z7532,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3273 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4738,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 Z1549 126),Z5363,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2272 107),(R Z6480 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z191,Z3525,Z191,Z191⟩,⟨(R Z1064 u22 22),(R Z4900 u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1731,(R Z5614 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2520 113),(R Z6824 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z354,Z3716,Z354,Z354⟩,⟨Z1208,(R Z5062 u78 78),Z1208,Z1208⟩,⟨Z1939,Z5789,Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R Z7227 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4152 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1385 u28 28),Z5194,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2076,Z6112,Z2076,Z2076⟩,⟨(R u64 Z2860 64),(R Z7652 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z926 86),(R (R Z4765 u78 78) u124 124),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1580,(R Z5408 u112 112),Z1580,Z1580⟩,⟨(R u109 Z2320 109),Z6588,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3572,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1138 86),(R Z4932 u112 112),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1784,Z5653,Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R Z6889 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z3793,Z372,Z372⟩,⟨Z1276,(R Z5104 u78 78),Z1276,Z1276⟩,⟨Z1984,(R Z5832 u124 124),Z1984,Z1984⟩,⟨(R u86 Z2773 86),Z7400,(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4302 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1445 92),(R Z5234 u127 127),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6188 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z7770,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3418,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z981,(R Z4798 u127 127),Z981,Z981⟩,⟨Z1599,(R Z5531 u127 127),Z1599,Z1599⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6680,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z295 u78 78),Z3606,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1155,Z4984,Z1155,Z1155⟩,⟨Z1853,(R Z5714 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z6983,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3829,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1314,(R (R Z5135 u78 78) u124 124),Z1314,Z1314⟩,⟨Z2020,(R (R Z5870 u124 124) u127 127),Z2020,Z2020⟩,⟨Z2812,Z7455,Z2812,Z2812⟩⟩,⟨⟨Z764,(R Z4496 u112 112),Z764,Z764⟩,⟨Z1475,(R Z5274 u124 124),Z1475,Z1475⟩,⟨Z2206,Z6336,Z2206,Z2206⟩,⟨(R u43 Z3005 43),Z7797,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u126 Z3205 126) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z791 16),(R (R Z4700 u112 112) u124 124),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1517,Z5336,Z1517,Z1517⟩,⟨(R u107 Z2240 107),Z6428,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z177,Z3495,Z177,Z177⟩,⟨Z1018,(R Z4867 u127 127),Z1018,Z1018⟩,⟨(R u64 Z1634 64),(R (R Z5580 u112 112) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2507 113),(R Z6781 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z340,Z3682,Z340,Z340⟩,⟨Z1189,(R Z5044 u124 124),Z1189,Z1189⟩,⟨Z1885,(R Z5771 u124 124),Z1885,Z1885⟩,⟨(R Z2676 u124 124),Z7142,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),(R Z3980 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1345 92),(R (R Z5173 u78 78) u112 112),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2055,Z6032,Z2055,Z2055⟩,⟨(R u64 Z2848 64),Z7536,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3283 64),Z35,Z35⟩,⟨Z883,Z4747,Z883,Z883⟩,⟨(R u86 Z1556 86),Z5374,(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 Z2299 45),Z6504,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3542,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1071 86),(R Z4907 u78 78),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1755,(R Z5624 u127 127),Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z6849,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3722,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1220,(R (R Z5068 u78 78) u112 112),Z1220,Z1220⟩,⟨Z1959,Z5798,Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z7239,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,(R (R Z4178 u78 78) u124 124),Z565,Z565⟩,⟨(R u92 Z1390 92),Z5198,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2085,Z6128,Z2085,Z2085⟩,⟨Z2872,(R Z7656 u88 88),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,Z4773,Z936,Z936⟩,⟨Z1584,(R Z5414 u127 127),Z1584,Z1584⟩,⟨(R u109 Z2324 109),Z6596,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z258,Z3578,Z258,Z258⟩,⟨(R (R u86 Z1142 86) u88 88),(R Z4947 u112 112),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨(R u107 Z1818 107),(R Z5671 u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R Z6905 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z386,Z3800,Z386,Z386⟩,⟨Z1281,(R Z5111 u78 78),Z1281,Z1281⟩,⟨Z1988,(R (R Z5844 u112 112) u124 124),Z1988,Z1988⟩,⟨(R u126 Z2777 126),Z7409,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4372,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1453 92),(R Z5246 u127 127),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨Z2174,Z6208,Z2174,Z2174⟩,⟨Z2949,Z7776,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z986,(R Z4821 u112 112),Z986,Z986⟩,⟨Z1604,(R Z5541 u127 127),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6713,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z307,Z3633,Z307,Z307⟩,⟨Z1159,(R Z4988 u124 124),Z1159,Z1159⟩,⟨Z1862,(R Z5738 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z7004,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,Z3847,Z465,Z465⟩,⟨Z1324,(R Z5144 u78 78),Z1324,Z1324⟩,⟨Z2026,Z5972,Z2026,Z2026⟩,⟨Z2820,Z7459,Z2820,Z2820⟩⟩,⟨⟨(R Z774 u80 80),(R Z4544 u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1489,(R Z5297 u127 127),Z1489,Z1489⟩,⟨(R u43 Z2216 43),(R Z6354 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z3209 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z795 16),(R (R Z4708 u112 112) u127 127),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1525,(R Z5347 u112 112),Z1525,Z1525⟩,⟨(R u43 Z2245 43),(R Z6452 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z182,Z3501,Z182,Z182⟩,⟨Z1025,Z4885,Z1025,Z1025⟩,⟨(R u64 (R u16 Z1641 16) 64),(R Z5593 u112 112),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨(R u113 Z2511 113),(R Z6794 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z346,Z3688,Z346,Z346⟩,⟨Z1193,(R (R Z5050 u112 112) u127 127),Z1193,Z1193⟩,⟨Z1889,(R Z5776 u124 124),Z1889,Z1889⟩,⟨Z2681,Z7193,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z519 43),(R Z4052 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1349 92),(R (R Z5180 u78 78) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2060,(R Z6056 u88 88),Z2060,Z2060⟩,⟨Z2852,(R Z7569 u88 88),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u22 22),(R Z4752 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1572,(R Z5381 u127 127),Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z6528,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3548,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1083,(R (R Z4916 u78 78) u112 112),Z1083,Z1083⟩,⟨Z1772,(R Z5637 u127 127),Z1772,Z1772⟩,⟨(R u49 Z2528 49),Z6853,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z363,Z3739,Z363,Z363⟩,⟨(R Z1225 u22 22),(R Z5074 u78 78),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨Z1966,(R Z5818 u112 112),Z1966,Z1966⟩,⟨(R Z2757 u22 22),Z7259,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4188 u78 78) u127 127),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1394 92),(R Z5207 u127 127),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2094,Z6144,Z2094,Z2094⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7678 u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3376,Z87,Z87⟩,⟨Z959,(R Z4781 u124 124),Z959,Z959⟩,⟨Z1588,(R Z5516 u112 112),Z1588,Z1588⟩,⟨(R u109 Z2328 109),Z6616,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z272 u22 22),Z3593,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R u86 Z1147 86) u88 88),Z4969,(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨(R u107 Z1830 107),(R Z5698 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),(R Z6947 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3814,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1301,(R Z5119 u78 78),Z1301,Z1301⟩,⟨Z1993,(R (R Z5854 u112 112) u124 124),Z1993,Z1993⟩,⟨Z2795,(R Z7428 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z682 16),(R Z4404 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z5253 u112 112),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨Z2178,Z6300,Z2178,Z2178⟩,⟨(R Z2971 u62 62),Z7782,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z139,Z3454,Z139,Z139⟩,⟨Z992,Z4827,Z992,Z992⟩,⟨Z1612,(R Z5561 u112 112),Z1612,Z1612⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6722,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z320,Z3641,Z320,Z320⟩,⟨Z1163,(R Z5001 u127 127),Z1163,Z1163⟩,⟨Z1870,(R Z5747 u124 124),Z1870,Z1870⟩,⟨Z2647,Z7044,Z2647,Z2647⟩⟩,⟨⟨Z478,Z3859,Z478,Z478⟩,⟨(R Z1329 u28 28),(R (R Z5152 u78 78) u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2041,Z5993,Z2041,Z2041⟩,⟨(R Z2835 u127 127),Z7492,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4578 u124 124),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1494,(R Z5303 u112 112),Z1494,Z1494⟩,⟨(R u43 Z2225 43),Z6368,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3269 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4733 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1543 u22 22) u62 62),Z5352,(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨(R u43 Z2249 43),(R Z6466 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z186,Z3519,Z186,Z186⟩,⟨(R u92 Z1035 92),(R Z4894 u112 112),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5605 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6809,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z350,Z3710,Z350,Z350⟩,⟨(R Z1197 u88 88),(R Z5057 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1924 109),(R (R Z5782 u112 112) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),Z7200,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4112 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1371,(R (R (R Z5186 u78 78) u112 112) u127 127),Z1371,Z1371⟩,⟨Z2064,Z6080,Z2064,Z2064⟩,⟨Z2856,Z7601,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z920 86),(R Z4758 u78 78),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1576,(R Z5398 u112 112),Z1576,Z1576⟩,⟨(R u109 Z2315 109),Z6580,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3559,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1128 86),Z4921,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1779,(R (R Z5646 u112 112) u127 127),Z1779,Z1779⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3765,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1255,(R Z5084 u78 78),Z1255,Z1255⟩,⟨Z1973,(R Z5827 u127 127),Z1973,Z1973⟩,⟨(R u126 Z2768 126),Z7269,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4252 u127 127),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1440 92),Z5225,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2100 u112 112),Z6160,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u49 Z2902 49),Z7702,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3385,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,Z4792,Z969,Z969⟩,⟨Z1592,Z5521,Z1592,Z1592⟩,⟨(R u45 Z2334 45),Z6648,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u86 Z285 86),Z3599,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1151,Z4979,Z1151,Z1151⟩,⟨Z1841,(R Z5704 u127 127),Z1841,Z1841⟩,⟨(R u49 Z2588 49),Z6962,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3820,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R (R Z5126 u78 78) u127 127),Z1306,Z1306⟩,⟨Z2006,(R (R Z5861 u124 124) u127 127),Z2006,Z2006⟩,⟨Z2807,Z7439,Z2807,Z2807⟩⟩,⟨⟨Z696,(R Z4450 u112 112),Z696,Z696⟩,⟨Z1467,(R Z5265 u124 124),Z1467,Z1467⟩,⟨Z2201,Z6316,Z2201,Z2201⟩,⟨(R u126 Z2990 126),Z7787,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨Z161,Z3462,Z161,Z161⟩,⟨Z999,(R Z4837 u127 127),Z999,Z999⟩,⟨(R Z1621 u127 127),Z5568,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2492 49),Z6739,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z329,Z3653,Z329,Z329⟩,⟨Z1168,Z5015,Z1168,Z1168⟩,⟨Z1876,(R Z5756 u112 112),Z1876,Z1876⟩,⟨Z2660,Z7098,Z2660,Z2660⟩⟩,⟨⟨Z489,Z3866,Z489,Z489⟩,⟨(R u92 Z1335 92),(R (R Z5160 u78 78) u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2047,Z6005,Z2047,Z2047⟩,⟨(R Z2839 u127 127),(R Z7509 u88 88),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4604 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1503,(R Z5309 u127 127),Z1503,Z1503⟩,⟨(R u107 Z2230 107),Z6384,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z3201 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z788 16),(R Z4676 u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1514,Z5332,Z1514,Z1514⟩,⟨(R u107 Z2237 107),Z6416,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z173,Z3489,Z173,Z173⟩,⟨(R Z1011 u28 28),Z4859,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1627,(R Z5576 u127 127),Z1627,Z1627⟩,⟨(R u49 Z2500 49),Z6758,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z334,Z3674,Z334,Z334⟩,⟨Z1186,(R Z5031 u112 112),Z1186,Z1186⟩,⟨Z1882,(R Z5765 u124 124),Z1882,Z1882⟩,⟨Z2670,Z7139,Z2670,Z2670⟩⟩,⟨⟨Z505,Z3882,Z505,Z505⟩,⟨Z1342,(R Z5168 u78 78),Z1342,Z1342⟩,⟨Z2052,Z6016,Z2052,Z2052⟩,⟨Z2844,Z7533,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3274 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4740,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u86 Z1550 86),(R Z5368 u112 112),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u107 Z2277 107),(R Z6484 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z192,Z3536,Z192,Z192⟩,⟨(R Z1065 u22 22),(R (R Z4902 u124 124) u127 127),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1742,(R Z5616 u127 127),Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z6830,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3718,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1209,(R Z5063 u78 78),Z1209,Z1209⟩,⟨Z1943,(R Z5791 u112 112),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z7229 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4170 u78 78) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1387 92),Z5195,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2078,Z6116,Z2078,Z2078⟩,⟨Z2863,(R Z7653 u88 88),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z927 86),(R (R Z4767 u78 78) u127 127),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1581,(R (R Z5409 u112 112) u124 124),Z1581,Z1581⟩,⟨(R u109 Z2321 109),Z6590,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3574,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1139 86),(R Z4934 u124 124),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u43 Z1789 43),(R Z5658 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z6892,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3794,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1278,(R Z5105 u78 78),Z1278,Z1278⟩,⟨Z1985,(R Z5834 u127 127),Z1985,Z1985⟩,⟨(R u126 Z2774 126),Z7402,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4304 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1447 92),Z5235,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6192,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),Z7771,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z983,Z4813,Z983,Z983⟩,⟨Z1600,Z5532,Z1600,Z1600⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6684,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,⟨Z1156,Z4985,Z1156,Z1156⟩,⟨Z1856,(R Z5716 u127 127),Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z7001,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1315,(R (R Z5137 u78 78) u127 127),Z1315,Z1315⟩,⟨Z2021,Z5956,Z2021,Z2021⟩,⟨Z2816,Z7456,Z2816,Z2816⟩⟩,⟨⟨Z767,(R Z4504 u124 124),Z767,Z767⟩,⟨Z1477,(R Z5276 u127 127),Z1477,Z1477⟩,⟨(R u43 Z2211 43),Z6340,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u43 Z3009 43),Z7810,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u126 Z3206 126) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u16 Z792 16),(R (R Z4705 u112 112) u127 127),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1519,(R Z5337 u124 124),Z1519,Z1519⟩,⟨(R u107 Z2241 107),Z6432,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z178,Z3496,Z178,Z178⟩,⟨Z1019,(R Z4878 u112 112),Z1019,Z1019⟩,⟨(R u64 (R u16 Z1635 16) 64),(R Z5581 u124 124),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨(R u113 Z2508 113),Z6784,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z341,Z3683,Z341,Z341⟩,⟨Z1190,(R Z5046 u127 127),Z1190,Z1190⟩,⟨Z1886,(R Z5773 u127 127),Z1886,Z1886⟩,⟨(R Z2678 u124 124),Z7188,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z3984,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1346 92),(R Z5174 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2056,Z6036,Z2056,Z2056⟩,⟨(R u64 Z2849 64),Z7537,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3284 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z898,(R Z4748 u124 124),Z898,Z898⟩,⟨(R u126 Z1558 126),(R Z5377 u112 112),(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u45 Z2307 45),Z6508,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3545,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1072 86),(R Z4908 u78 78),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1756,(R Z5627 u112 112),Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6850,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z359,Z3733,Z359,Z359⟩,⟨(R Z1222 u22 22),(R Z5069 u78 78),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1962,(R Z5807 u112 112),Z1962,Z1962⟩,⟨Z2731,Z7240,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4179 u78 78) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1391 92),(R Z5203 u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2087,Z6134,Z2087,Z2087⟩,⟨Z2878,(R Z7657 u88 88),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,Z4774,Z941,Z941⟩,⟨Z1585,(R (R Z5416 u124 124) u127 127),Z1585,Z1585⟩,⟨(R u109 Z2325 109),Z6604,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z262,Z3579,Z262,Z262⟩,⟨(R (R u86 Z1143 86) u88 88),Z4948,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨(R u107 Z1819 107),(R Z5682 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),Z6906,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z392,Z3810,Z392,Z392⟩,⟨Z1286,(R (R Z5112 u78 78) u124 124),Z1286,Z1286⟩,⟨Z1990,(R (R Z5846 u112 112) u127 127),Z1990,Z1990⟩,⟨(R u126 (R u86 Z2778 86) 126),Z7414,(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4401 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1456 92),Z5247,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨Z2175,Z6216,Z2175,Z2175⟩,⟨Z2961,Z7777,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,Z4822,Z988,Z988⟩,⟨Z1606,(R Z5546 u112 112),Z1606,Z1606⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6714,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z308,Z3635,Z308,Z308⟩,⟨Z1160,(R Z4990 u127 127),Z1160,Z1160⟩,⟨Z1863,(R Z5743 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z7005,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3848,Z471,Z471⟩,⟨Z1325,(R (R Z5145 u78 78) u124 124),Z1325,Z1325⟩,⟨Z2028,Z5976,Z2028,Z2028⟩,⟨Z2823,Z7463,Z2823,Z2823⟩⟩,⟨⟨(R Z775 u80 80),(R Z4552 u127 127),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1490,(R Z5298 u112 112),Z1490,Z1490⟩,⟨(R u43 Z2218 43),(R Z6356 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u126 Z3210 126) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z796 16),(R Z4712 u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1531,Z5348,Z1531,Z1531⟩,⟨(R u43 Z2246 43),(R Z6458 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z183,Z3506,Z183,Z183⟩,⟨(R u92 Z1029 92),(R Z4889 u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u64 (R u16 Z1645 16) 64),(R Z5597 u127 127),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨(R u113 Z2512 113),Z6797,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z347,Z3691,Z347,Z347⟩,⟨Z1194,(R Z5051 u124 124),Z1194,Z1194⟩,⟨Z1890,(R Z5778 u127 127),Z1890,Z1890⟩,⟨(R u49 Z2682 49),Z7194,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4070,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1351,(R (R Z5182 u78 78) u127 127),Z1351,Z1351⟩,⟨Z2061,Z6060,Z2061,Z2061⟩,⟨Z2853,Z7598,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u22 22),(R Z4754 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1573,(R Z5392 u112 112),Z1573,Z1573⟩,⟨(R u45 Z2312 45),Z6572,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3551,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1094,(R Z4917 u78 78),Z1094,Z1094⟩,⟨Z1774,(R Z5638 u112 112),Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z6854,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3741,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1226,(R Z5077 u78 78),Z1226,Z1226⟩,⟨Z1967,Z5819,Z1967,Z1967⟩,⟨(R (R Z2759 u22 22) u62 62),Z7260,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u92 Z599 92),Z4216,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1395 92),Z5222,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2096 u112 112),Z6148,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7679 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨Z960,(R Z4783 u127 127),Z960,Z960⟩,⟨Z1589,Z5517,Z1589,Z1589⟩,⟨Z2329,Z6620,Z2329,Z2329⟩⟩,⟨⟨(R u86 Z276 86),Z3595,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1148,(R Z4974 u112 112),Z1148,Z1148⟩,⟨Z1833,(R (R Z5699 u112 112) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6950,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3816,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1302,(R (R Z5122 u78 78) u112 112),Z1302,Z1302⟩,⟨Z1994,(R (R Z5856 u112 112) u127 127),Z1994,Z1994⟩,⟨Z2796,(R Z7429 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z683 16),(R Z4410 u124 124),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z5257 u127 127),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨Z2179,(R Z6304 u88 88),Z2179,Z2179⟩,⟨(R u126 Z2978 126),Z7783,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z141,Z141⟩,⟨Z993,(R Z4833 u112 112),Z993,Z993⟩,⟨Z1615,(R Z5563 u124 124),Z1615,Z1615⟩,⟨(R u64 (R u16 Z2455 16) 64),Z6725,(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩⟩,⟨⟨Z321,Z3642,Z321,Z321⟩,⟨Z1164,(R Z5007 u112 112),Z1164,Z1164⟩,⟨Z1873,(R Z5749 u127 127),Z1873,Z1873⟩,⟨Z2648,Z7045,Z2648,Z2648⟩⟩,⟨⟨Z480,Z3860,Z480,Z480⟩,⟨(R Z1330 u28 28),(R Z5153 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2043,Z5994,Z2043,Z2043⟩,⟨Z2836,(R Z7503 u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z780 16),(R Z4580 u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1497,(R (R Z5304 u112 112) u124 124),Z1497,Z1497⟩,⟨(R u107 Z2227 107),Z6372,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3270 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4734,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1544 u22 22) u62 62),(R Z5358 u112 112),(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,⟨(R u43 Z2250 43),(R Z6468 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z188,Z3521,Z188,Z188⟩,⟨(R Z1038 u88 88),(R (R Z4895 u112 112) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5607 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6812,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z351,Z3712,Z351,Z351⟩,⟨(R Z1198 u88 88),(R Z5059 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1925 109),(R Z5783 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2700 49),Z7206,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4120 u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1381 u28 28),(R (R Z5187 u78 78) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2066,Z6084,Z2066,Z2066⟩,⟨(R u64 Z2857 64),Z7602,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z921 86),(R Z4760 u78 78),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1577,Z5399,Z1577,Z1577⟩,⟨(R u109 Z2316 109),Z6582,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3566,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 Z1129 86),Z4924,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1780,(R Z5647 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2549 113),Z6870,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z369,Z3769,Z369,Z369⟩,⟨Z1258,(R (R Z5085 u78 78) u124 124),Z1258,Z1258⟩,⟨Z1975,(R Z5828 u112 112),Z1975,Z1975⟩,⟨(R u126 (R u86 Z2769 86) 126),Z7270,(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4294 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1441 92),Z5228,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R Z2101 u112 112),Z6176,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u113 Z2921 113),Z7703,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3412,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z970,(R Z4794 u112 112),Z970,Z970⟩,⟨Z1593,Z5522,Z1593,Z1593⟩,⟨(R u45 Z2336 45),Z6660,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z286,Z3601,Z286,Z286⟩,⟨Z1152,Z4980,Z1152,Z1152⟩,⟨Z1847,Z5708,Z1847,Z1847⟩,⟨(R u113 Z2602 113),(R Z6973 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3822,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R Z5127 u78 78),Z1307,Z1307⟩,⟨Z2008,(R (R Z5863 u112 112) u124 124),Z2008,Z2008⟩,⟨Z2809,Z7442,Z2809,Z2809⟩⟩,⟨⟨Z724,(R Z4452 u112 112),Z724,Z724⟩,⟨Z1468,(R Z5267 u127 127),Z1468,Z1468⟩,⟨Z2202,Z6320,Z2202,Z2202⟩,⟨(R u126 Z2991 126),Z7788,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨Z162,Z3463,Z162,Z162⟩,⟨Z1001,(R Z4844 u112 112),Z1001,Z1001⟩,⟨(R Z1622 u127 127),(R Z5569 u124 124),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u49 Z2493 49),Z6742,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z330,Z3654,Z330,Z330⟩,⟨Z1169,(R Z5016 u112 112),Z1169,Z1169⟩,⟨Z1877,(R Z5758 u124 124),Z1877,Z1877⟩,⟨Z2661,(R Z7109 u88 88),Z2661,Z2661⟩⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,⟨(R u92 Z1336 92),(R Z5161 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2048,Z6006,Z2048,Z2048⟩,⟨Z2840,Z7513,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z784 16),(R Z4632 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1506,(R (R Z5311 u124 124) u127 127),Z1506,Z1506⟩,⟨(R u107 Z2232 107),Z6388,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31170 ok31170)
