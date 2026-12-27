import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s21097 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144016568389681176) (lf 57349) (lf 57349)) (node (lf 1564815) (lf 1071972721200316458) (lf 1564815) (lf 1564815)) (lf 15101272277) (lf 14020088513050138345532)) (node (node (lf 11476787339) (lf 105564391079976) (lf 11476787339) (lf 11476787339)) (node (lf 9224227823600260169882) (lf 8560145008904202862600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990891) (lf 3359007)) (node (node (lf 12550627475) (lf 116561118134336) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 140753326931980) (lf 565315) (lf 565315)) (lf 68726792478765) (lf 3285391)) (node (node (lf 57727112241189) (lf 8855392020763685584954) (lf 57727112241189) (lf 57727112241189)) (node (lf 129757137707204) (lf 6936804524210208047140) (lf 129757137707204) (lf 129757137707204)) (lf 9224480056519836713138) (lf 1008913531129298998))) (node (node (node (lf 1597579) (lf 1144030862041055256) (lf 1597579) (lf 1597579)) (node (lf 131954281644200) (lf 882780298318807048) (lf 131954281644200) (lf 131954281644200)) (lf 2056403) (lf 9445872510601273245884)) (node (node (lf 13892706439) (lf 9371864816135868874792) (lf 13892706439) (lf 13892706439)) (node (lf 35738356244535) (lf 91270202834956) (lf 35738356244535) (lf 35738356244535)) (lf 15906709733) (lf 3326247)) (node (node (lf 10551960982613777399830) (lf 138552156323916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 1153025967741452302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104127590605) (lf 3441023)) (node (node (lf 12416524453) (lf 7600977402648716738632) (lf 12416524453) (lf 12416524453)) (node (lf 630857) (lf 6936777503711955402790) (lf 630857) (lf 630857)) (lf 8523800679) (lf 927853686511222860))) (node (node (node (lf 11074084997) (lf 123155906297886) (lf 11074084997) (lf 11074084997)) (node (lf 105015777091763) (lf 6789140484234552836104) (lf 105015777091763) (lf 105015777091763)) (lf 16980353237) (lf 141304359002353)) (node (node (lf 46730922074131) (lf 7600878308063751618604) (lf 46730922074131) (lf 46730922074131)) (node (lf 17114341567) (lf 882795691481792524) (lf 17114341567) (lf 17114341567)) (lf 15638257831) (lf 3473729)) (node (node (lf 319523) (lf 139654889193596) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 828755800662409258) (lf 110514274869385) (lf 110514274869385)) (lf 13503521126143666995278) (lf 1144021518340046878)) (node (node (lf 11611234443) (lf 8855446073854818779212) (lf 11611234443) (lf 11611234443)) (node (lf 102762089264516544363790356) (lf 7231970447087142141994) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443580601) (lf 864777994168942616))) (node (node (node (lf 1122313) (lf 7527172388865490616350) (lf 1122313) (lf 1122313)) (node (lf 105565532897448) (lf 6936804508817045258248) (lf 105565532897448) (lf 105565532897448)) (lf 141302345441441) (lf 3195139)) (node (node (lf 31337759285257) (lf 123157516910646) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047702584) (lf 846777889042399244) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 8855486620552901755048) (lf 3440993)) (node (node (lf 1368103) (lf 7527136375461634375738) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 140753327358060) (lf 13893197963) (lf 13893197963)) (lf 7584211053) (lf 13087801408)) (node (node (lf 11611234469) (lf 950352989393338382) (lf 11611234469) (lf 11611234469)) (node (lf 2023641) (lf 8560172059089269456956) (lf 2023641) (lf 2023641)) (lf 8523833403) (lf 1080958476085461016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954873077803057176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040419471) (lf 140751649783858) (lf 16040419471) (lf 16040419471)) (lf 1843417) (lf 139105067245805)) (node (node (lf 909820593553129611) (lf 116559507521576) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 68723570860077) (lf 1153049057083326472) (lf 68723570860077) (lf 68723570860077)) (lf 8929278100447367282850) (lf 3522847)) (node (node (lf 12684845205) (lf 139650862661696) (lf 12684845205) (lf 12684845205)) (node (lf 1613893) (lf 8707601871202370748430) (lf 1613893) (lf 1613893)) (lf 68726792233005) (lf 3178869)) (node (node (lf 31338833158153) (lf 9372026955618059157562) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998018190) (lf 7231970443788607258660) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1675407238955417700) (lf 918841538850160698))) (node (node (node (lf 1089541) (lf 9371702681051725103134) (lf 1089541) (lf 1089541)) (node (lf 102816619585683) (lf 6124958618387998687240) (lf 102816619585683) (lf 102816619585683)) (lf 2056347) (lf 14093884496544365527102)) (node (node (lf 122893) (lf 100067101294636) (lf 122893) (lf 122893)) (node (lf 69823350956087) (lf 104464342564876) (lf 69823350956087) (lf 69823350956087)) (lf 16443613413) (lf 3244331)) (node (node (lf 88521357582479) (lf 131955220676686) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670172895966150788) (lf 6936714443421567451156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298240007368016167116) (lf 1597464)) (node (node (lf 128105521160357) (lf 9298077857433082495048) (lf 128105521160357) (lf 128105521160357)) (node (lf 7584096329) (lf 8560136018197622521894) (lf 7584096329) (lf 7584096329)) (lf 2023655) (lf 1144026468625399884))) (node (node (node (lf 13221798021) (lf 6863008537417445982238) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 8781388844198808289288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2072797) (lf 17249067233)) (node (node (lf 116558232961156) (lf 9371783753541599313964) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551866551) (lf 140748494503948) (lf 140200551866551) (lf 140200551866551)) (lf 13282160193960349040680) (lf 3178821)) (node (node (lf 1368227) (lf 9297996782744185028662) (lf 1368227) (lf 1368227)) (node (lf 1044953874296258756) (lf 1062942981286101034) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507192058063) (lf 11543085091)) (node (node (lf 8633913990596238000266) (lf 8855392031758801862734) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9003002018649834406084) (lf 1153024870108856362) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 15638143161) (lf 1144001175226662936))) (node (node (node (lf 4899282953) (lf 9298077834343338311710) (lf 4899282953) (lf 4899282953)) (node (lf 33539064487979) (lf 8707691939896383438856) (lf 33539064487979) (lf 33539064487979)) (lf 1153045214564941984) (lf 3178761)) (node (node (lf 10330573028832560988168) (lf 105565599039546) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691421857) (lf 1044938474622779404) (lf 106115691421857) (lf 106115691421857)) (lf 8255299691) (lf 3162467)) (node (node (lf 88859811120682653817520134) (lf 9298023806540972556346) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167996997) (lf 8560036937906308562980) (lf 5167996997) (lf 5167996997)) (lf 132507192107241) (lf 15033172003)) (node (node (lf 12684992677) (lf 950362886474530852) (lf 12684992677) (lf 12684992677)) (node (lf 1728663) (lf 8781713131959281877052) (lf 1728663) (lf 1728663)) (lf 16980598971) (lf 13422362648)))) (node (node (node (node (lf 1335429) (lf 1080976068271767576) (lf 1335429) (lf 1335429)) (node (lf 1417385) (lf 140751649882174) (lf 1417385) (lf 1417385)) (lf 1007643) (lf 141304224653501)) (node (node (lf 1171471) (lf 139649252048936) (lf 1171471) (lf 1171471)) (node (lf 139101174472891) (lf 747675606019325964) (lf 139101174472891) (lf 139101174472891)) (lf 7047258181) (lf 3260709)) (node (node (lf 103364831690900) (lf 123158724870216) (lf 103364831690900) (lf 103364831690900)) (node (lf 97926681115943859833552900) (lf 6936804512115580141582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104127639757) (lf 3219847)) (node (node (lf 10920940896786378440712) (lf 8855355995265201438784) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 647245) (lf 9002857874867945439268) (lf 647245) (lf 647245)) (lf 139104664576213) (lf 1144021520219095098))) (node (node (node (lf 4630585349) (lf 8855211861385427648542) (lf 4630585349) (lf 4630585349)) (node (lf 1089971177395601554) (lf 7010402333927667777544) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 8389402717) (lf 141304358985967)) (node (node (lf 1204243) (lf 112161729380396) (lf 1204243) (lf 1204243)) (node (lf 69823216705567) (lf 130852622024716) (lf 69823216705567) (lf 69823216705567)) (lf 16443547813) (lf 3424567)) (node (node (lf 8191210140627843104910) (lf 131955623329876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503843527) (lf 765702107344224292) (lf 15503843527) (lf 15503843527)) (lf 9298226494919463764140) (lf 10940039198)) (node (node (lf 15637749897) (lf 8265096218100487585864) (lf 15637749897) (lf 15637749897)) (node (lf 696403) (lf 8781695105466144456742) (lf 696403) (lf 696403)) (lf 17114783975) (lf 1135023667417153620))) (node (node (node (lf 9597689991) (lf 7379535385880762466334) (lf 9597689991) (lf 9597689991)) (node (lf 35737953558569) (lf 8560036922513145774088) (lf 35737953558569) (lf 35737953558569)) (lf 778271) (lf 17249050817)) (node (node (lf 3691192343) (lf 8855355984270085161004) (lf 3691192343) (lf 3691192343)) (node (lf 12819292319) (lf 828755793682972684) (lf 12819292319) (lf 12819292319)) (lf 15638257865) (lf 3342661)) (node (node (lf 88255274378863047984037892) (lf 9371810780636921724982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044953874296258696) (lf 140749435043890) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175194319) (lf 878304193461829676)) (node (node (lf 59926403964965) (lf 9298239990318203011150) (lf 59926403964965) (lf 59926403964965)) (node (lf 974937) (lf 1153025970157371442) (lf 974937) (lf 974937)) (lf 1108019664322756792) (lf 954855485616750616))) (node (node (node (lf 110512261111941) (lf 9371873817837565493278) (lf 110512261111941) (lf 110512261111941)) (node (lf 103916399583387) (lf 7010609499510527197192) (lf 103916399583387) (lf 103916399583387)) (lf 1892581) (lf 3178765)) (node (node (lf 3959676955) (lf 116560715481146) (lf 3959676955) (lf 3959676955)) (node (lf 106115557171361) (lf 1044939574134423564) (lf 106115557171361) (lf 106115557171361)) (lf 15906726091) (lf 3211625)) (node (node (lf 15503532199) (lf 8265060181606887161914) (lf 15503532199) (lf 15503532199)) (node (lf 59928551661581) (lf 6789167521225479897124) (lf 59928551661581) (lf 59928551661581)) (lf 16175177961) (lf 16107462768)) (node (node (lf 1062952877763674276) (lf 950357389318963242) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1630359) (lf 8560172060188781084734) (lf 1630359) (lf 1630359)) (lf 16846315707) (lf 15033171992)))) (node (node (node (node (lf 1335431) (lf 1080977167783411736) (lf 1335431) (lf 1335431)) (node (lf 1974441) (lf 765686706262343688) (lf 1974441) (lf 1974441)) (lf 2056413) (lf 9445872513900345131196)) (node (node (lf 10671480971) (lf 7600923341861002149928) (lf 10671480971) (lf 10671480971)) (node (lf 16980123837) (lf 1062927584632881164) (lf 16980123837) (lf 16980123837)) (lf 7315693605) (lf 3211559)) (node (node (lf 120958896783508) (lf 113263388508236) (lf 120958896783508) (lf 120958896783508)) (node (lf 125908377215173) (lf 8707709957593427836942) (lf 125908377215173) (lf 125908377215173)) (lf 132507057823949) (lf 3506557)) (node (node (lf 11342766217) (lf 8265069192104676802624) (lf 11342766217) (lf 11342766217)) (node (lf 794703) (lf 1153049058962374692) (lf 794703) (lf 794703)) (lf 139104664461525) (lf 1008916280780783688))) (node (node (node (lf 2483200005) (lf 109961766567966) (lf 2483200005) (lf 2483200005)) (node (lf 34638441930803) (lf 846764700003172360) (lf 34638441930803) (lf 34638441930803)) (lf 15101305037) (lf 9445881521099197104318)) (node (node (lf 12013707411) (lf 131952938975276) (lf 12013707411) (lf 12013707411)) (node (lf 12953575607) (lf 801730896981164044) (lf 12953575607) (lf 12953575607)) (lf 7449927719) (lf 3350935)) (node (node (lf 15100813471) (lf 138553498501216) (lf 15100813471) (lf 15100813471)) (node (lf 4899512329) (lf 140748495519780) (lf 4899512329) (lf 4899512329)) (lf 69826572574799) (lf 918841536971112478)) (node (node (lf 10994736873683535806474) (lf 9372026963314640552008) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728659) (lf 8560090984400371990570) (lf 1728659) (lf 1728659)) (lf 17249001705) (lf 1144037463741677664))) (node (node (node (lf 10134610055) (lf 7527136360068471586846) (lf 10134610055) (lf 10134610055)) (node (lf 1405154423445192728) (lf 6936741458422261956616) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 1826975) (lf 17248952513)) (node (node (lf 10671546503) (lf 105565330604086) (lf 10671546503) (lf 10671546503)) (node (lf 9371810785588751548574) (lf 1062942977795899404) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15638241449) (lf 3391835)) (node (node (lf 1026915284316102818) (lf 9371864823832450269238) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893214411) (lf 140750106132540) (lf 13893214411) (lf 13893214411)) (lf 17114718415) (lf 13087719478)) (node (node (lf 33538124849165) (lf 116009885581324) (lf 33538124849165) (lf 33538124849165)) (node (lf 778263) (lf 1153051259327840312) (lf 778263) (lf 778263)) (lf 8523849851) (lf 837764092583575576))) (node (node (node (lf 109962438189188) (lf 9372026940224896368670) (lf 109962438189188) (lf 109962438189188)) (node (lf 9224227824150620029098) (lf 8781496930589865377800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1876131) (lf 3457297)) (node (node (lf 1532059) (lf 139650460008506) (lf 1532059) (lf 1532059)) (node (lf 12953526433) (lf 140750642249740) (lf 12953526433) (lf 12953526433)) (lf 16846250155) (lf 3244397)) (node (node (lf 8486322021408760414342) (lf 8855364999165921312826) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120960038027460) (lf 8707628904894762926116) (lf 120960038027460) (lf 120960038027460)) (lf 1990771) (lf 17046986878)) (node (node (lf 1958059) (lf 950363986388828202) (lf 1958059) (lf 1958059)) (lf 5973385241) (lf 68727329366077) (lf 900819985864507416))))) (node (node (node (node (node (lf 90117) (lf 918839882200645656) (lf 90117) (lf 90117)) (node (lf 1958079) (lf 1098994318964588586) (lf 1958079) (lf 1958079)) (lf 14564368585) (lf 14020088509751603462204)) (node (node (lf 13624270987) (lf 109962437656616) (lf 13624270987) (lf 13624270987)) (node (lf 1548349) (lf 1153025967338799112) (lf 1548349) (lf 1548349)) (lf 1925315) (lf 3408159)) (node (node (lf 12550627467) (lf 123158187999296) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 738678309348737038) (lf 1614019) (lf 1614019)) (lf 68727060930637) (lf 3342703)) (node (node (lf 31338833174537) (lf 9298167921729048674362) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998051014) (lf 8560118002699601379364) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2007157) (lf 1080963977066709046))) (node (node (node (lf 1335443) (lf 92369580261406) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 1062924286097981448) (lf 1466419) (lf 1466419)) (lf 1728667) (lf 2089087)) (node (node (lf 13892837519) (lf 8265069178910537269288) (lf 13892837519) (lf 13892837519)) (node (lf 35738356244511) (lf 93469226123276) (lf 35738356244511) (lf 35738356244511)) (lf 16443580645) (lf 3424553)) (node (node (lf 10551960982613777399822) (lf 139651667968076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 765699907515662356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139104127590573) (lf 3506559)) (node (node (lf 11342749833) (lf 7822338331533634011208) (lf 11342749833) (lf 11342749833)) (node (lf 7584096333) (lf 6936804525309719674918) (lf 7584096333) (lf 7584096333)) (lf 8523800631) (lf 1008918477656555596))) (node (node (node (lf 13221568645) (lf 131951999451166) (lf 13221568645) (lf 13221568645)) (node (lf 101717107957927) (lf 6936714436824497684488) (lf 101717107957927) (lf 101717107957927)) (lf 1810645) (lf 141304359002337)) (node (node (lf 1243039678052057092) (lf 7379535393577343860780) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140200686117023) (lf 1044925280483049484) (lf 140200686117023) (lf 140200686117023)) (lf 15503777959) (lf 3506497)) (node (node (lf 352291) (lf 7084387493895012302902) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 846770199171924010) (lf 128107668906181) (lf 128107668906181)) (lf 140203907735787) (lf 954870334661230632)) (node (node (lf 15772000427) (lf 9298167931624653324364) (lf 15772000427) (lf 15772000427)) (node (lf 102762974726248130400632852) (lf 8560136020396645777450) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248887001) (lf 918821190502694936))) (node (node (node (lf 4899020805) (lf 9298059819944828796958) (lf 4899020805) (lf 4899020805)) (node (lf 1531963) (lf 7010591485112017682440) (lf 1531963) (lf 1531963)) (lf 1153045214564942040) (lf 3252619)) (node (node (lf 10330428896601853558792) (lf 131953610063926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926223028284) (lf 140749836845068) (lf 175926223028284) (lf 175926223028284)) (lf 1925227) (lf 3490145)) (node (node (lf 10846928731713944436742) (lf 7600923351756606799930) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15772246155) (lf 6272640672762163413028) (lf 15772246155) (lf 15772246155)) (lf 7584211049) (lf 13826023502)) (node (node (lf 15906218155) (lf 950352989795991572) (lf 15906218155) (lf 15906218155)) (node (lf 1777815) (lf 1153029269363392572) (lf 1777815) (lf 1777815)) (lf 17114833147) (lf 12214255640)))) (node (node (node (node (lf 1106053) (lf 1008916274136809496) (lf 1106053) (lf 1106053)) (node (lf 16040386703) (lf 140750105501756) (lf 16040386703) (lf 16040386703)) (lf 1777865) (lf 139105067180221)) (node (node (lf 3020005387) (lf 123156577386536) (lf 3020005387) (lf 3020005387)) (node (lf 68723839311917) (lf 1153051256106614792) (lf 68723839311917) (lf 68723839311917)) (lf 1876069) (lf 3178789)) (node (node (lf 12684894357) (lf 112163608428616) (lf 12684894357) (lf 12684894357)) (node (lf 46734412161093) (lf 6936723447322287325198) (lf 46734412161093) (lf 46734412161093)) (lf 110016382146554406048989228) (lf 3252619)) (node (node (lf 57728185999397) (lf 9372080998813587701818) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 8560136017098110894116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1675403390463279188) (lf 1080966176089964602))) (node (node (node (lf 872488965) (lf 94568603549726) (lf 872488965) (lf 872488965)) (node (lf 133603213631667) (lf 6272532570977943535624) (lf 133603213631667) (lf 133603213631667)) (lf 9224371956932425629850) (lf 14093884494345342271550)) (node (node (lf 122889) (lf 102266124582956) (lf 122889) (lf 122889)) (node (lf 69823350956063) (lf 107762877497356) (lf 69823350956063) (lf 69823350956063)) (lf 15906676933) (lf 3309867)) (node (node (lf 105014166282383) (lf 138552290541646) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893181639) (lf 6936741465019331723284) (lf 13893181639) (lf 13893181639)) (lf 9298240007368016167084) (lf 878294296917508126)) (node (node (lf 128104447385737) (lf 7822347338732888768584) (lf 128104447385737) (lf 128104447385737)) (node (lf 794697) (lf 8707709970787567370278) (lf 794697) (lf 794697)) (lf 2023607) (lf 1008919577168183374))) (node (node (node (lf 882795696851320965) (lf 7084369466302363254814) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 9076653869361651826838) (lf 1153011673687425032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 794719) (lf 17249067201)) (node (node (lf 1237015) (lf 7527172396562072010796) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 846767993437601804) (lf 12819325087) (lf 12819325087)) (lf 108807456308923179341512744) (lf 3195205)) (node (node (lf 1400995) (lf 9371783759039157452854) (lf 1400995) (lf 1400995)) (node (lf 972888033719779464) (lf 1098971778305130538) (lf 972888033719779464) (lf 972888033719779464)) (lf 16175194343) (lf 11544059948)) (node (node (lf 1417261) (lf 8855446074954330406990) (lf 1417261) (lf 1417261)) (node (lf 8117540287063797563540) (lf 1153025969620500522) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153056760913527000) (lf 11274616856))) (node (node (node (lf 40134926082057) (lf 9371864810638310735902) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638576115755) (lf 8781478916191355863048) (lf 34638576115755) (lf 34638576115755)) (lf 843877) (lf 3211529)) (node (node (lf 10330573028832560971784) (lf 109963645616186) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575609) (lf 1062952873400696844) (lf 12953575609) (lf 12953575609)) (lf 7449960491) (lf 3195235)) (node (node (lf 10847144912192639614982) (lf 9371810782835944980538) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7315497029) (lf 8781397866791225835556) (lf 7315497029) (lf 7315497029)) (lf 16175194349) (lf 15033720928)) (node (node (lf 15906218149) (lf 1004406082002976804) (lf 15906218149) (lf 15906218149)) (node (lf 1827015) (lf 1153051259596275772) (lf 1827015) (lf 1827015)) (lf 17114816755) (lf 13690830872)))) (node (node (node (node (lf 1597573) (lf 1144026463994478616) (lf 1597573) (lf 1597573)) (node (lf 1581229) (lf 87970057125896) (lf 1581229) (lf 1581229)) (lf 104576584825608356753915930) (lf 139104664527037)) (node (node (lf 5301854223) (lf 9371783751342576058408) (lf 5301854223) (lf 5301854223)) (node (lf 12685107373) (lf 765690004797243404) (lf 12685107373) (lf 12685107373)) (lf 7047258149) (lf 3309861)) (node (node (lf 120957017735316) (lf 131954818023496) (lf 120957017735316) (lf 120957017735316)) (node (lf 117111747322053) (lf 7010609502809062080526) (lf 117111747322053) (lf 117111747322053)) (lf 139104127639725) (lf 3375485)) (node (node (lf 10920940896786378424328) (lf 9298077853035035983936) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 6510207049) (lf 1153024869706203172) (lf 6510207049) (lf 6510207049)) (lf 16980549861) (lf 918844288233209928))) (node (node (node (lf 1409392645) (lf 100066161770526) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376418857106) (lf 1152999579059339272) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 8389369941) (lf 140204310388927)) (node (node (lf 3422724115) (lf 113261241024556) (lf 3422724115) (lf 3422724115)) (node (lf 69823216672799) (lf 134151156957196) (lf 69823216672799) (lf 69823216672799)) (lf 15369543845) (lf 3506487)) (node (node (lf 8191210140627843072142) (lf 138552693194836) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893165191) (lf 846766900637040676) (lf 13893165191) (lf 13893165191)) (lf 9298240007367613317292) (lf 13087522846)) (node (node (lf 8560118005452542083208) (lf 8855392028460266979400) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1745107) (lf 1153049059096592422) (lf 1745107) (lf 1745107)) (lf 17114783927) (lf 1144030866671910996))) (node (node (node (lf 10134560903) (lf 8855274911780210950174) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558553) (lf 8781397851398063046664) (lf 35737953558553) (lf 35737953558553)) (lf 1843423) (lf 141304224686305)) (node (node (lf 3691241495) (lf 8855364991469339918380) (lf 3691241495) (lf 3691241495)) (node (lf 17114325175) (lf 846770192460890124) (lf 17114325175) (lf 17114325175)) (lf 15638257833) (lf 3391829)) (node (node (lf 10773348921001831055364) (lf 8855337975369133785142) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1044953874296242312) (lf 1062950677867495480) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 17114718443) (lf 12214255651)) (node (node (lf 33538124898317) (lf 9298167936022699835476) (lf 33538124898317) (lf 33538124898317)) (node (lf 729111) (lf 7010609525898806263864) (lf 729111) (lf 729111)) (lf 1153056760108089528) (lf 1008898681950502936))) (node (node (node (lf 92368171745412) (lf 9298113863140357341214) (lf 92368171745412) (lf 92368171745412)) (node (lf 138001394393259) (lf 7231970428395444469768) (lf 138001394393259) (lf 138001394393259)) (lf 1925349) (lf 3244301)) (node (node (lf 1302683) (lf 123157785346106) (lf 1302683) (lf 1302683)) (node (lf 12953559201) (lf 1062953972912341004) (lf 12953559201) (lf 12953559201)) (lf 15906726059) (lf 3309929)) (node (node (lf 12282290311) (lf 8855355991966666555450) (lf 12282290311) (lf 12282290311)) (node (lf 130305886871749) (lf 6936741473815424745508) (lf 130305886871749) (lf 130305886871749)) (lf 17248952557) (lf 16107724912)) (node (node (lf 1400999) (lf 950360687853895722) (lf 1400999) (lf 1400999)) (node (lf 2023575) (lf 1153051260133146692) (lf 2023575) (lf 2023575)) (lf 16846250171) (lf 16107044888)))) (node (node (node (node (lf 1597575) (lf 1135020364117164056) (lf 1597575) (lf 1597575)) (node (lf 1974465) (lf 828737101985054728) (lf 1974465) (lf 1974465)) (lf 1810587) (lf 9445872513900345000124)) (node (node (lf 113810124955787) (lf 7822320299542938452008) (lf 113810124955787) (lf 113810124955787)) (node (lf 16980091053) (lf 87970862497804) (lf 16980091053) (lf 16980091053)) (lf 7852564549) (lf 3227943)) (node (node (lf 120958896832660) (lf 116561923440716) (lf 120958896832660) (lf 120958896832660)) (node (lf 117111478853765) (lf 8781496933888400261134) (lf 117111478853765) (lf 117111478853765)) (lf 139104396091597) (lf 3359103)) (node (node (lf 15637749927) (lf 9371873836529263165504) (lf 15637749927) (lf 15637749927)) (node (lf 925775) (lf 8781713118765142343716) (lf 925775) (lf 925775)) (lf 1135041812513980628) (lf 1080973874818842696))) (node (node (node (lf 4630683653) (lf 112160789856286) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796967) (lf 1062937482117349384) (lf 31339772796967) (lf 31339772796967)) (lf 16980386013) (lf 9445881518900173848766)) (node (node (lf 12013723795) (lf 138550008840236) (lf 12013723795) (lf 12013723795)) (node (lf 106115691372703) (lf 828752495148040204) (lf 106115691372703) (lf 106115691372703)) (lf 16040927463) (lf 3375425)) (node (node (lf 15101075617) (lf 139653010145376) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 765703206855852070) (lf 57729259970569) (lf 57729259970569)) (lf 69826438324303) (lf 1008913529518686238)) (node (node (lf 90068884532266470469812234) (lf 8265069198701746569292) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 1153019372550635562) (lf 1744981) (lf 1744981)) (lf 17249001657) (lf 1135039060579942512))) (node (node (node (lf 13355835527) (lf 7600923336363444011038) (lf 13355835527) (lf 13355835527)) (node (lf 12953526455) (lf 7231889363602151653384) (lf 12953526455) (lf 12953526455)) (lf 1843297) (lf 17248821441)) (node (node (lf 12282224791) (lf 109963377180726) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 1071950177184858124) (lf 1581121) (lf 1581121)) (lf 16175145161) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 8265069186607118663734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772262603) (lf 140750240350270) (lf 15772262603) (lf 15772262603)) (lf 9372026984762366017742) (lf 12483584058)) (node (node (lf 59927477723173) (lf 116011093688332) (lf 59927477723173) (lf 59927477723173)) (node (lf 974871) (lf 7231979464182001549372) (lf 974871) (lf 974871)) (lf 8389615675) (lf 900814488306286616))) (node (node (node (lf 1006739467) (lf 94569274638376) (lf 1006739467) (lf 1006739467)) (node (lf 9224227824150620029082) (lf 9002857859474782650376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1925351) (lf 3277077)) (node (node (lf 10671579283) (lf 109964048269376) (lf 10671579283) (lf 10671579283)) (node (lf 17248559289) (lf 1062977062656868364) (lf 17248559289) (lf 17248559289)) (lf 15772246187) (lf 3309933)) (node (node (lf 1384489) (lf 9298086856935755857978) (lf 1384489) (lf 1384489)) (node (lf 129756131049668) (lf 8781415881189735350308) (lf 129756131049668) (lf 129756131049668)) (lf 7852679219) (lf 17047249022)) (node (node (lf 1564839) (lf 950367284923760682) (lf 1564839) (lf 1564839)) (lf 6510288969) (lf 14020088513050675347548) (lf 927841584031383576))))) (node (node (node (node (node (lf 90119) (lf 927847081589604376) (lf 90119) (lf 90119)) (node (lf 1958031) (lf 140751649718314) (lf 1958031) (lf 1958031)) (lf 1777877) (lf 141304224768237)) (node (node (lf 11476885643) (lf 112161460944936) (lf 11476885643) (lf 11476885643)) (node (lf 35738222026797) (lf 8707908112678497615880) (lf 35738222026797) (lf 35738222026797)) (lf 1925283) (lf 3440927)) (node (node (lf 10805797013) (lf 131954281152576) (lf 10805797013) (lf 10805797013)) (node (lf 1630403) (lf 140748226936846) (lf 1630403) (lf 1630403)) (lf 68727060930605) (lf 3457393)) (node (node (lf 57728185999399) (lf 9371954898024021098554) (lf 57728185999399) (lf 57728185999399)) (node (lf 999912930287337614) (lf 1153022670682914852) (lf 999912930287337614) (lf 999912930287337614)) (lf 68727329415253) (lf 1080971125167358006))) (node (node (node (lf 1597587) (lf 7084306415907579953182) (lf 1597587) (lf 1597587)) (node (lf 63225878437907) (lf 140746615259144) (lf 63225878437907) (lf 63225878437907)) (lf 2056395) (lf 14093884496544902529118)) (node (node (lf 927828394254614662) (lf 9298086847040151207976) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823350956091) (lf 101165807632396) (lf 69823350956091) (lf 69823350956091)) (lf 15638241477) (lf 3162411)) (node (node (lf 10551960982613777367054) (lf 116562057658446) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 1062937482922655764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307497500845) (lf 3539327)) (node (node (lf 15637749925) (lf 8265060189303468556360) (lf 15637749925) (lf 15637749925)) (node (lf 794701) (lf 8560118003799113007142) (lf 794701) (lf 794701)) (lf 2023667) (lf 1008918479804039244))) (node (node (node (lf 11074183301) (lf 138549069316126) (lf 11074183301) (lf 11074183301)) (node (lf 7010591510958326464662) (lf 7231862342004387381256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16980353229) (lf 141304359002305)) (node (node (lf 14295408787) (lf 7600896322462261133356) (lf 14295408787) (lf 14295408787)) (node (lf 12819325111) (lf 1062939679260966924) (lf 12819325111) (lf 12819325111)) (lf 9076870068535266164902) (lf 3522881)) (node (node (lf 417827) (lf 8264979114614571089974) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 882798996190953514) (lf 128106595131529) (lf 128106595131529)) (lf 16175194347) (lf 1135014319756378152)) (node (node (lf 12550758539) (lf 9372081008709192351820) (lf 12550758539) (lf 12550758539)) (node (lf 134704738771141) (lf 8707709972986590625834) (lf 134704738771141) (lf 134704738771141)) (lf 17248886969) (lf 927828389891653656))) (node (node (node (lf 2751668233) (lf 7600977379558972555294) (lf 2751668233) (lf 2751668233)) (node (lf 34638710399027) (lf 7231952413996934955016) (lf 34638710399027) (lf 34638710399027)) (lf 1013431976714764448) (lf 3293443)) (node (node (lf 10330573011789929414664) (lf 138550679928886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028280) (lf 855787287454646284) (lf 175926223028280) (lf 175926223028280)) (lf 7449976939) (lf 3514795)) (node (node (lf 10847144912192706764834) (lf 7822284280641524072506) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8634004080183119200394) (lf 6789149506826970382372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7584194665) (lf 14228414548)) (node (node (lf 130303739125925) (lf 116009886548010) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728711) (lf 8707908141265799938108) (lf 1728711) (lf 1728711)) (lf 16980599027) (lf 12482723864)))) (node (node (node (node (lf 1138821) (lf 1135017065582231576) (lf 1138821) (lf 1138821)) (node (lf 16040583311) (lf 140751649865788) (lf 16040583311) (lf 16040583311)) (lf 1007709) (lf 141304224719085)) (node (node (lf 5167751181) (lf 131952670539816) (lf 5167751181) (lf 5167751181)) (node (lf 1423205656064114732) (lf 87970459795468) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 7315726437) (lf 3195173)) (node (node (lf 14832378005) (lf 113263120072776) (lf 14832378005) (lf 14832378005)) (node (lf 97926681079912863791333380) (lf 7010510423617259749390) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 110016824868412175078228012) (lf 3449251)) (node (node (lf 57727112224777) (lf 7600977398250670227520) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510207053) (lf 8707709969688055742500) (lf 6510207053) (lf 6510207053)) (lf 16980549875) (lf 1080971125435793466))) (node (node (node (lf 1409359877) (lf 6862963501421172195358) (lf 1409359877) (lf 1409359877)) (node (lf 837769598262853778) (lf 6789041405042750504968) (lf 837769598262853778) (lf 837769598262853778)) (lf 6510321749) (lf 115457101795695841518534718)) (node (node (lf 106505) (lf 105564659515436) (lf 106505) (lf 106505)) (node (lf 34638576148511) (lf 127554087092236) (lf 34638576148511) (lf 34638576148511)) (lf 15906676901) (lf 3162419)) (node (node (lf 8191075032088930599054) (lf 139651802185806) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503794375) (lf 1153024868632461332) (lf 15503794375) (lf 15503794375)) (lf 8855504637150434525356) (lf 774708756708950046)) (node (node (lf 12416524425) (lf 8265069196502723313736) (lf 12416524425) (lf 12416524425)) (node (lf 925769) (lf 1153024869840420902) (lf 925769) (lf 925769)) (lf 17114783987) (lf 1008922877850550356))) (node (node (node (lf 2617319431) (lf 9371765731446508404766) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 6789149491433807593480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 778319) (lf 17249050865)) (node (node (lf 2080579607) (lf 7822338316140471222316) (lf 2080579607) (lf 2080579607)) (node (lf 17114325179) (lf 140748628738060) (lf 17114325179) (lf 17114325179)) (lf 13282128667113555558440) (lf 3227973)) (node (node (lf 1466531) (lf 7527136373262611120182) (lf 1466531) (lf 1466531)) (node (lf 1044945627757707400) (lf 140748898172970) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140203907735759) (lf 13087637548)) (node (node (lf 33538124898341) (lf 9298167932724164952142) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834406036) (lf 1153051258388316202) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153056760913526968) (lf 837761893560287256))) (node (node (node (lf 79791760605869319544422404) (lf 8265069173412979130398) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103916399648939) (lf 9002839845076273135624) (lf 103916399648939) (lf 103916399648939)) (lf 942183) (lf 3293449)) (node (node (lf 1269787) (lf 112162668904506) (lf 1269787) (lf 1269787)) (node (lf 12953575585) (lf 1071960072789655564) (lf 12953575585) (lf 12953575585)) (lf 16040960235) (lf 3309923)) (node (node (lf 12282306727) (lf 8855337977568157040698) (lf 12282306727) (lf 12282306727)) (node (lf 5167947789) (lf 1153012775078117412) (lf 5167947789) (lf 5167947789)) (lf 16175194345) (lf 15033172035)) (node (node (lf 15906349229) (lf 140752454975524) (lf 15906349229) (lf 15906349229)) (node (lf 1826967) (lf 1153052359107919932) (lf 1826967) (lf 1826967)) (lf 17114816747) (lf 13825064984)))) (node (node (node (node (lf 1138823) (lf 954876376337989656) (lf 1138823) (lf 1138823)) (node (lf 1974445) (lf 738665108095467528) (lf 1974445) (lf 1974445)) (lf 1810643) (lf 139104127525053)) (node (node (lf 43432789794827) (lf 7379562412976084877352) (lf 43432789794827) (lf 43432789794827)) (node (lf 16980091067) (lf 846754799297871884) (lf 16980091067) (lf 16980091067)) (lf 7852630117) (lf 3326245)) (node (node (lf 990895282853200020) (lf 138551887888456) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 125907840344261) (lf 7231970431693979353102) (lf 125907840344261) (lf 125907840344261)) (lf 130307900154029) (lf 3391869)) (node (node (lf 11342766245) (lf 9371864829330008408128) (lf 11342766245) (lf 11342766245)) (node (lf 647241) (lf 8707908128071660404772) (lf 647241) (lf 647241)) (lf 16980549845) (lf 927851487487967304))) (node (node (node (lf 2483134469) (lf 102265185058846) (lf 2483134469) (lf 2483134469)) (node (lf 8929061901273685835922) (lf 6936642379230459625480) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 8389369933) (lf 9445881521099734106334)) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (node (lf 12953575611) (lf 17181179916) (lf 12953575611) (lf 12953575611)) (lf 7449944167) (lf 3277113)) (node (node (lf 8191210140077751713934) (lf 139652204838996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 1062939682751217700) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 819744752982736926)) (node (node (lf 1400875) (lf 9298167929425630068808) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 1153051258119880742) (lf 1728707) (lf 1728707)) (lf 16577781943) (lf 1135030262339436640))) (node (node (node (lf 11208302727) (lf 9297996769550045495326) (lf 11208302727) (lf 11208302727)) (node (lf 31339772715033) (lf 1153012773199069192) (lf 31339772715033) (lf 31339772715033)) (lf 1827023) (lf 141304224686273)) (node (node (lf 10671546515) (lf 8855446056262632734764) (lf 10671546515) (lf 10671546515)) (node (lf 140200551833759) (lf 855777391849848844) (lf 140200551833759) (lf 140200551833759)) (lf 16175145189) (lf 3490133)) (node (node (lf 10773348923200854310916) (lf 7600977392753112088630) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 855787294031331388) (lf 1663051) (lf 1663051)) (lf 17114718439) (lf 12215148598)) (node (node (lf 59927477723179) (lf 9298240000213807661152) (lf 59927477723179) (lf 59927477723179)) (node (lf 974931) (lf 8707709980683172020280) (lf 974931) (lf 974931)) (lf 1153055660596461752) (lf 11543085080))) (node (node (node (lf 109960357789828) (lf 8855446048566051340318) (lf 109960357789828) (lf 109960357789828)) (node (lf 138001260109995) (lf 8560136001704948105224) (lf 138001260109995) (lf 138001260109995)) (lf 1990885) (lf 3293453)) (node (node (lf 1269907) (lf 131953878499386) (lf 1269907) (lf 1269907)) (node (lf 17248559293) (lf 1071961172301299724) (lf 17248559293) (lf 17248559293)) (lf 16846282987) (lf 3342697)) (node (node (lf 15503646887) (lf 9298077849736501100602) (lf 15503646887) (lf 15503646887)) (node (lf 130306960629957) (lf 7010528450110397169700) (lf 130306960629957) (lf 130306960629957)) (lf 17248952553) (lf 16912769148)) (node (node (lf 1564843) (lf 950362886877184042) (lf 1564843) (lf 1564843)) (node (lf 9076798002143725928598) (lf 1153051262549065832) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9372081034555501134010) (lf 16912449560)))) (node (node (node (node (lf 1204363) (lf 1144027563506122776) (lf 1204363) (lf 1204363)) (node (lf 12953428137) (lf 846751500762972168) (lf 12953428137) (lf 12953428137)) (lf 2056415) (lf 9445872513899808129212)) (node (node (lf 13892706443) (lf 8265042157312772997160) (lf 13892706443) (lf 13892706443)) (node (lf 1135012671898730668) (lf 846758097832804364) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 7852564517) (lf 3260711)) (node (node (lf 1302559) (lf 123158993305676) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1153024868229808142) (lf 125908377247941) (lf 125908377247941)) (lf 139104396091565) (lf 3383707)) (node (node (lf 101716168335497) (lf 9298239982621621616704) (lf 101716168335497) (lf 101716168335497)) (node (lf 6510190665) (lf 1153051257985663012) (lf 6510190665) (lf 6510190665)) (lf 2023543) (lf 1135017070347386952))) (node (node (node (lf 4630814725) (lf 113260301500446) (lf 4630814725) (lf 4630814725)) (node (lf 34638441930791) (lf 140748226887688) (lf 34638441930791) (lf 34638441930791)) (lf 1843421) (lf 9408965512754617893054)) (node (node (lf 7748434236364146507923) (lf 139649520484396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117047) (lf 846766893925957644) (lf 140200686117047) (lf 140200686117047)) (lf 16577798375) (lf 3408193)) (node (node (lf 123158188531870) (lf 138554572243056) (lf 123158188531870) (lf 123158188531870)) (node (lf 7047028745) (lf 1062940782262845478) (lf 7047028745) (lf 7047028745)) (lf 69826438291535) (lf 1080971123556745246)) (node (node (lf 10994736881380117200906) (lf 8855365009061525962828) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135043605) (lf 6936804527508742930474) (lf 64327135043605) (lf 64327135043605)) (lf 17248985321) (lf 1144052856904466556))) (node (node (node (lf 11208417415) (lf 8855301933377975222302) (lf 11208417415) (lf 11208417415)) (node (lf 12416639145) (lf 6789203534629336137736) (lf 12416639145) (lf 12416639145)) (lf 6510321753) (lf 9482770506746634698944)) (node (node (lf 12282159239) (lf 112162400469046) (lf 12282159239) (lf 12282159239)) (node (lf 35738356260921) (lf 140748897206284) (lf 35738356260921) (lf 35738356260921)) (lf 16175145129) (lf 3375457)) (node (node (lf 1026913085091496068) (lf 8855364996966898057270) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758980235) (lf 1062957274937262148) (lf 13758980235) (lf 13758980235)) (lf 1974385) (lf 13087752250)) (node (node (lf 59926403915789) (lf 122608163454988) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777875) (lf 8707718990081450033212) (lf 1777875) (lf 1777875)) (lf 8523833459) (lf 918828887084204056))) (node (node (node (lf 2885787659) (lf 100066832859176) (lf 2885787659) (lf 2885787659)) (node (lf 9224227824150619963546) (lf 1153024867827154952) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1990887) (lf 3375385)) (node (node (lf 10671579275) (lf 112163071557696) (lf 10671579275) (lf 10671579275)) (node (lf 17248559265) (lf 140753058463756) (lf 17248559265) (lf 17248559265)) (lf 9224444023324234301610) (lf 3162479)) (node (node (lf 31338833174565) (lf 9371873833230728282170) (lf 31338833174565) (lf 31338833174565)) (node (lf 129757137707210) (lf 1153014974101405732) (lf 129757137707210) (lf 129757137707210)) (lf 16443662515) (lf 918841538581725238)) (node (node (lf 1368207) (lf 1044951123436044330) (lf 1368207) (lf 1368207)) (lf 6510288921) (lf 14020088513050675347516) (lf 864793387331960856))))) (node (node (node (node (node (lf 155655) (lf 1144019866924613656) (lf 155655) (lf 155655)) (node (lf 12819193999) (lf 140752455024682) (lf 12819193999) (lf 12819193999)) (lf 15101272265) (lf 141304224768189)) (node (node (lf 13624500363) (lf 113260972589096) (lf 13624500363) (lf 13624500363)) (node (lf 68723839311931) (lf 8781695088973470040072) (lf 68723839311931) (lf 68723839311931)) (lf 1990851) (lf 3490079)) (node (node (lf 12684894363) (lf 138551351017536) (lf 12684894363) (lf 12684894363)) (node (lf 1663171) (lf 6936714440123032567822) (lf 1663171) (lf 1663171)) (lf 62129722466349) (lf 3482023)) (node (node (lf 57727112241161) (lf 9298239979323086733370) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 7010609514903689986084) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 68727329300565) (lf 1144021519950659638))) (node (node (node (lf 7158066364012550996100) (lf 7600815249972386922526) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920813158002606098) (lf 6051171642093026263048) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1663131) (lf 14093884496544902398014)) (node (node (lf 1006739465) (lf 9371873823335123632168) (lf 1006739465) (lf 1006739465)) (node (lf 35738356211743) (lf 103364830920716) (lf 35738356211743) (lf 35738356211743)) (lf 15638241445) (lf 3195179)) (node (node (lf 88521357615247) (lf 123159127523406) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670170696942895236) (lf 6272631656766815633428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104127393965) (lf 1335320)) (node (node (lf 101716168319113) (lf 8855355999663247949896) (lf 101716168319113) (lf 101716168319113)) (node (lf 925773) (lf 1153022670817132582) (lf 925773) (lf 925773)) (lf 2089207) (lf 1135019269370642508))) (node (node (node (lf 13221666949) (lf 139648580960286) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 8560027915313891016712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810637) (lf 17249067249)) (node (node (lf 14295408773) (lf 8855274919476792344620) (lf 14295408773) (lf 14295408773)) (node (lf 105015911309471) (lf 1071946878649925644) (lf 105015911309471) (lf 105015911309471)) (lf 1908841) (lf 3547567)) (node (node (lf 1351843) (lf 8855274924974350483510) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 1044928582776586282) (lf 128107668906121) (lf 128107668906121)) (lf 140203907735783) (lf 1144021519011135528)) (node (node (lf 15772115115) (lf 8265096221399022469198) (lf 15772115115) (lf 15772115115)) (node (lf 134704470204565) (lf 8781496949281563050026) (lf 134704470204565) (lf 134704470204565)) (lf 17248755897) (lf 1134993975837704216))) (node (node (node (lf 4899151881) (lf 8265060166213724373022) (lf 4899151881) (lf 4899151881)) (node (lf 34638710399019) (lf 8560117987306438590472) (lf 34638710399019) (lf 34638710399019)) (lf 9445746397716005191840) (lf 3350935)) (node (node (lf 10330573028832560988180) (lf 139650191573046) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 175926223011896) (lf 882808885621522444) (lf 175926223011896) (lf 175926223011896)) (lf 7315742763) (lf 3539297)) (node (node (lf 10847144904496058220550) (lf 8855301948771138011194) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 6936723459416915230756) (lf 1679437) (lf 1679437)) (lf 1657386792662171752) (lf 14228676692)) (node (node (lf 130304812884139) (lf 950352990869733412) (lf 130304812884139) (lf 130304812884139)) (node (lf 2023635) (lf 1153049060572987452) (lf 2023635) (lf 2023635)) (lf 16980599019) (lf 12885426200)))) (node (node (node (node (lf 1204357) (lf 927853678659469336) (lf 1204357) (lf 1204357)) (node (lf 1071961176328683662) (lf 140752455172156) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 761883) (lf 141304224653533)) (node (node (lf 9887797121270128132100) (lf 138549740404776) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953559227) (lf 738668406630367244) (lf 12953559227) (lf 12953559227)) (lf 7852597349) (lf 3227941)) (node (node (lf 14832607393) (lf 116561655005256) (lf 14832607393) (lf 14832607393)) (node (lf 97926681115941660810297348) (lf 6936741461720796839950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104396091627) (lf 3187075)) (node (node (lf 57728185999369) (lf 8265060184905422045248) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583948877) (lf 8781496945983028166692) (lf 7583948877) (lf 7583948877)) (lf 16443662549) (lf 1135014320964337722))) (node (node (node (lf 2483101701) (lf 7527046288075924013086) (lf 2483101701) (lf 2483101701)) (node (lf 1089973376620322978) (lf 6936615357632695353352) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 6510321741) (lf 141304358985975)) (node (node (lf 149534520999944) (lf 109962706092076) (lf 149534520999944) (lf 149534520999944)) (node (lf 69823216705591) (lf 129753110380556) (lf 69823216705591) (lf 69823216705591)) (lf 16443547845) (lf 3359031)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512007) (lf 747687708834709540) (lf 13490512007) (lf 13490512007)) (lf 9298240007368015970476) (lf 878296495940796446)) (node (node (lf 15637881001) (lf 8855365006862502707272) (lf 15637881001) (lf 15637881001)) (node (lf 925793) (lf 8707908129171172032550) (lf 925793) (lf 925793)) (lf 16577880247) (lf 1080980471888609364))) (node (node (node (lf 2617368583) (lf 7084387480700872769566) (lf 2617368583) (lf 2617368583)) (node (lf 1515577) (lf 6936723444023752441864) (lf 1515577) (lf 1515577)) (lf 1040479) (lf 17249050849)) (node (node (lf 1677910023) (lf 8265060173910305767468) (lf 1677910023) (lf 1677910023)) (node (lf 140200551866527) (lf 801734195516096524) (lf 140200551866527) (lf 140200551866527)) (lf 16175145191) (lf 3293509)) (node (node (lf 1351717) (lf 7600923349557583544374) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 1062947379332612146) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17114734831) (lf 837764099630121004)) (node (node (lf 24741897609229) (lf 9371954909019137376334) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 1153024870645727282) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153056760913395896) (lf 927833887449874456))) (node (node (node (lf 110512261111943) (lf 9298086841542593069086) (lf 110512261111943) (lf 110512261111943)) (node (lf 138001394393267) (lf 1153022668803866632) (lf 138001394393267) (lf 138001394393267)) (lf 106994141370981130044981282) (lf 3326217)) (node (node (lf 2080595987) (lf 113262180548666) (lf 2080595987) (lf 2080595987)) (node (lf 12953559225) (lf 140750105313292) (lf 12953559225) (lf 12953559225)) (lf 16846266603) (lf 3342691)) (node (node (lf 11342766215) (lf 9371846811632964010042) (lf 11342766215) (lf 11342766215)) (node (lf 7315496973) (lf 6567806592340562624548) (lf 7315496973) (lf 7315496973)) (lf 17248952559) (lf 15033983072)) (node (node (lf 130304812884133) (lf 950352991003951142) (lf 130304812884133) (lf 130304812884133)) (node (lf 2023623) (lf 1153055657642852412) (lf 2023623) (lf 2023623)) (lf 17114816699) (lf 14227767320)))) (node (node (node (node (lf 1204359) (lf 1008919572671741976) (lf 1204359) (lf 1204359)) (node (lf 1581225) (lf 747672307484426248) (lf 1581225) (lf 1581225)) (lf 1810635) (lf 9445872513900345131228)) (node (node (lf 43432789794823) (lf 7527136365566029725736) (lf 43432789794823) (lf 43432789794823)) (node (lf 12953559213) (lf 855761998686830604) (lf 12953559213) (lf 12953559213)) (lf 7315693637) (lf 3162407)) (node (node (lf 120958896832666) (lf 139651399532616) (lf 120958896832666) (lf 120958896832666)) (node (lf 112713432342661) (lf 8560136005003482988558) (lf 112713432342661) (lf 112713432342661)) (lf 139104396091621) (lf 3416479)) (node (node (lf 12416524455) (lf 7822347334334842257472) (lf 12416524455) (lf 12416524455)) (node (lf 7584096335) (lf 8781695104366632828964) (lf 7584096335) (lf 7584096335)) (lf 16443547861) (lf 954873085252239432))) (node (node (node (lf 4630618117) (lf 105563719991326) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 765699906710355976) (lf 1499191) (lf 1499191)) (lf 15101305045) (lf 9445881521099733975230)) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117051) (lf 765702099425329164) (lf 140200686117051) (lf 140200686117051)) (lf 7047274535) (lf 3178813)) (node (node (lf 12953329823) (lf 131956428636256) (lf 12953329823) (lf 12953329823)) (node (lf 7047028805) (lf 1071946882005975076) (lf 7047028805) (lf 7047028805)) (lf 69826572574823) (lf 878301993499017246)) (node (node (lf 10994520700901422022666) (lf 9298239987019668127816) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1990867) (lf 6936777505910978658346) (lf 1990867) (lf 1990867)) (lf 17249001717) (lf 1135030264486920288))) (node (node (node (lf 13355786375) (lf 9371783745845017919518) (lf 13355786375) (lf 13355786375)) (node (lf 35737953443865) (lf 6789167505832317108232) (lf 35737953443865) (lf 35737953443865)) (lf 2089183) (lf 17248952545)) (node (node (lf 12282159251) (lf 102266795671606) (lf 12282159251) (lf 12282159251)) (node (lf 17114325151) (lf 1044928579017981964) (lf 17114325151) (lf 17114325151)) (lf 15638241481) (lf 3359067)) (node (node (lf 774711505958748292) (lf 8265060179407863906358) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302231115) (lf 1062952876890751036) (lf 5302231115) (lf 5302231115)) (lf 16040911055) (lf 12214362166)) (node (node (lf 59926403964941) (lf 950352988990685192) (lf 59926403964941) (lf 59926403964941)) (node (lf 679959) (lf 1153024871048380472) (lf 679959) (lf 679959)) (lf 2056315) (lf 819749693805658136))) (node (node (node (lf 109962438189190) (lf 9298167906335885885470) (lf 109962438189190) (lf 109962438189190)) (node (lf 7010609527555859234970) (lf 8707709954294892953608) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1876163) (lf 3326221)) (node (node (lf 1269899) (lf 138550948364346) (lf 1269899) (lf 1269899)) (node (lf 141300197728417) (lf 140750239547404) (lf 141300197728417) (lf 141300197728417)) (lf 16040943819) (lf 3178861)) (node (node (lf 15503515783) (lf 9371864826031473524794) (lf 15503515783) (lf 15503515783)) (node (lf 1062970472097464516) (lf 8560054952304818077732) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1153054011731837160) (lf 16913031292)) (node (node (lf 1400975) (lf 1004406082405629994) (lf 1400975) (lf 1400975)) (lf 6510288981) (lf 2072701) (lf 17046683672)))) (node (node (node (node (lf 1335435) (lf 1080980466318344216) (lf 1335435) (lf 1335435)) (node (lf 16174653609) (lf 855758700151930888) (lf 16174653609) (lf 16174653609)) (lf 1728715) (lf 9335178535360133824700)) (node (node (lf 10671480967) (lf 7600977385056530694184) (lf 10671480967) (lf 10671480967)) (node (lf 1564735) (lf 90170691190796) (lf 1564735) (lf 1564735)) (lf 6778560549) (lf 3309863)) (node (node (lf 10551960965571011592206) (lf 131955086458956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 8560145012202737745934) (lf 117111747289221) (lf 117111747289221)) (lf 132507057627309) (lf 3408255)) (node (node (lf 128104447402121) (lf 9372026958916594040896) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583932489) (lf 6936741474914936373286) (lf 7583932489) (lf 7583932489)) (lf 8523800691) (lf 1144024269602144328))) (node (node (node (lf 10000343173) (lf 116558836432926) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855638) (lf 6125057697579801018376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832804045) (lf 17249067261)) (node (node (lf 1220629) (lf 6863008545114027376684) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 855774093314916364) (lf 12953575583) (lf 12953575583)) (lf 15638257863) (lf 3440961)) (node (node (lf 303139) (lf 139654083887216) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 801734202898137130) (lf 128106595147973) (lf 128106595147973)) (lf 13503584177088541573222) (lf 1135014319085289502)) (node (node (lf 12550774955) (lf 9371873843126332932172) (lf 12550774955) (lf 12550774955)) (node (lf 102762974726248130400632900) (lf 7010609518202224869418) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17248985273) (lf 10603446296))) (node (node (node (lf 13356032135) (lf 9371810767442782191646) (lf 13356032135) (lf 13356032135)) (node (lf 12953526441) (lf 6936777487219280986120) (lf 12953526441) (lf 12953526441)) (lf 1585320401457348696) (lf 3162371)) (node (node (lf 819742003734659206) (lf 116560447045686) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702584) (lf 846774590507466764) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638012073) (lf 3408225)) (node (node (lf 1026915284114751620) (lf 9371954895824997842998) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 1062977066146562152) (lf 15772278987) (lf 15772278987)) (lf 62129856946281) (lf 12886237248)) (node (node (lf 59927477723149) (lf 17181696012) (lf 59927477723149) (lf 59927477723149)) (node (lf 1777863) (lf 1153025970828460092) (lf 1777863) (lf 1777863)) (lf 8523833451) (lf 927836086473162776))) (node (node (node (lf 2885804043) (lf 102265856147496) (lf 2885804043) (lf 2885804043)) (node (lf 9224218816401005428890) (lf 7231979435594699227144) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1892547) (lf 3424537)) (node (node (lf 12550660251) (lf 113262583201856) (lf 12550660251) (lf 12550660251)) (node (lf 9445602264933595545760) (lf 1071986461069115404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1941613) (lf 3211631)) (node (node (lf 22542605918217) (lf 8265096210403906191418) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097464516) (lf 6936777502612443775012) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16846315699) (lf 954870335600754742)) (node (node (lf 1958055) (lf 1062965521945559082) (lf 1958055) (lf 1958055)) (lf 5973286937) (lf 14020088513050675216444) (lf 1080966172666970136))))))
set_option maxRecDepth 524288 in
private def p21097 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf22699c4570c7e169c31b43cd8b2a0f32698c6bb05c934be3268cba9a5b111430e4c93854603341708c93194534ae65286bc980f0b2407f8c071a4d34a61588279889e09e2657c44f195d349e22c80db01fe04d2692c359085534462c88488848f112c21885d91a21091612283f3048d09e613c81209a2b16cc22b86451a292ffe22c8bfe9a470a1c1704d218242347e64982e49a3b32441714c39876630e268dc5531a3316b42d88488986f0ecc61b4d17882232d2363c453080e118a362c6c70d8934562f186369a27019c0744d118c4e32fc22f4d0b88a604e46854cb386a632ca15dc0f30575343e1db842a99670b1413d827d045632ca686c4c109c1342e06d82d117f5342604c80269a0f179430d4d058b56173a26ac4d50dc6122267cc29119f1334e03380e48dc7143c2f38616879b11041e646818d761b0c38e86e50d021b8c6698120996332c406686e702421a2636386888d631c343584d038dc23406386867e99ff16a42d2848899fb10f46734c9d8e3a327267dc4490bd20a5430d47158e2e1c543004cf98bd2186a357c71d01fe17a4357823f0596088c13d4cf78d761b0c38e86e50d021b8c090840f08bd33d638e86af047d33ce1548cad995a32e2648cc910e3533c622b82c3025e10a431b4cef88ae0b0c5fd4ccb99961a02676c5ed0bd61222661c3b70bd61602343c68719860b8a675c4570bde0b3c31e4ce9876610fc1e64ce787660f32672c4470231338e18983c899c31aec1714cdf894214aa66ec3b30791336e37286e299b3112430b4569888a13b42b48c8699af02e41164cd5819a328a03cc45705ae153c31d407780ee002c03c4c9989aa3262630c4bb09423182669c3d308bd33462c78597199f154c2aa8488999b153c31a4547889218722a1c5430a8e1222664c44f1991332e38e86dc993b113c64e42bb88b20aec06d812e9993117c36e871d193b1a0438d8c9c993f113c64f4cc797fa0b84662c6e319871b943614cc18816136c2e9465b88a6102432d4cbf8dba32f638e871a9977111428d861c9973113c2d182a90c4d32de36e8bfc996b113c2d182b30c4d32ce0e3848897ff0b1c06d8bfe8cb704ec32d4cb187fa117a657c627195b1c6c38e86bb05c132ae1558451193f10c46478c9f0e2a0f4438b86df08bd32562298c9499530cac1a84ca7982a17fa652c7170e29328e22882a301e2048232dc43d0cb6119a650c3b107ee0f0c60c8bfc993f113c2ec8c8f0c4e1c5438b871e993b04841ed862699370b3431b42b78bde169c22b864b056e18da64ac4091929305660a87149933169c22b84cf091217b42a1863489ef0ecc2cb84f70911164e2c685930911325e3728686992b10ec327846699271a04648c71d0d75323e2ec85fe86c70d8c2154151807a0542646c40308860f2a645c43f06260f2a644c5b30c6d017e0a484c300bd321e250852c82a704fc0a94165847a12e40b24c85810a10aa641c40b07e9320643d8c7f84ae1f5263ec4eb18f131ee02c83f498f301fc0dc4c778b56102c26f85d082cb04fc0be816498eb0c041b8831098e705342bf82308d9f1b6c3674c718d2e1a2a0aac13f02a931be4748c6d856220da635c32f004d31a603e808e98cf0c041de830e98cb0a8c150883298c7100c1fa4c618ad213822eac13f0926055202fc05f02f10f1e02383c68b9b17341f085d498bf13b42954101820604040134c5d856a09da62dc4450c35316635486631855197e32f80088cc319840044c578602126c1de831097ef051c5fb4c5586ea0dcc21546ad8e1e1ab2310c42506f905760a384a702b9186630c84190c41314e0a3815c98a3016c1fa432986060ca2377c4b102b3051c0ac4533828e14ca34bc70f0d2d1a6e0a3804909660572331c6630d35199e23786670ddd313e2948c4d89de13c4215415f828e12c42be815f001e08c2625c6990d4f1c443534c4981f209ea35bc3810d6d311e0a3815e988b0e043384c4386060124259832498830c0c02484b3064d30fe0a081648d4b051c253815887031c3c352437b8702105c1bd4c3d98360462286c50d1877023c37d86758db619d261cc403186f110c1e6470b8ce61b3638586cc986b15f41194c3380fa075c0474157828e055a618c147009212cc0ad4c2f8df21a3e385868e985b13ec04381c88a6712c42be8233001e057a297c52f08e614ca615c143009e059a614c71d0d0130966128c29134e0e444d74c29874e0e6c4d04c27829a03d407c8232984b0eb41d083951379308e02684b702cd308622984090cae119a608c453182104b6079812c983f11546064b63828204fc0a18b6286870d0c19f83f486a717cc2f8848881fb300409a80fd004d0d361a983df06990f1e18183c7095e0ca260ec1470966057a27bc4f709ea10aa60dc0f501ee009a60cc6df0da71c5c3694c1781fa022260ac7170dbd0f661ed83d90c4d304e22a832b18230d641c24c0f88a6303619583889817114c21c8462981317a430f4c0788ae16cc2f7863d180b082413e4c0381d21a0438e867c84f3189c34386e50e4509c61388085039109de13c842904ed300606a80fb0269148628885210911144e289852309112ffe07f812e97fb112c1fb842d08bd2fee079812e97f3034c0904bf7808a057a560c0b90461291609f81509443291401a802f14412916560802b1489) (ReplayFast.packedGroup 6 0x380e02183289c030c1c2154dff8a9e18ea3f0c21b0fc137764568ddd043622e232cc659198137f605f81189997332c5fe4ddd915a04ec6ee4dfb858234526fcc419085204626fbc2c10ab218ea6fac4bb19d937ce1f981348e43174c2f685eb0976128c24446e599da18d2359c2b711791ac635986b1192e1c843724df182da21ea6f7c0f10562178464446458c8a178c22482990c3537b6032887a9bd70d646f4c205070537960068de49bcf17bc13d4de5888e30f26f1c0ed023137860e3827c823f024c08f4db181e236c26efc503116137761d788b69bb712ac1924d7581a635d2209c5db0825376632486649baf336c22f4dd58a36145c1924dd38bde18f26e8c3ef06a1373e19583829b9b14842f386169abb145c6ae4dcb884e0df26e4c32709560df226ac64d09a9371e09a809f8132027c0134d8786b2361a6e2c6470b4e174a6e1c63f0bc637062d386349ab711246ad4dbf845616026dec5a31b01136626c84889b7712cc1944db9855a03c46994db78aaa154c2c94db589da14b26d9c3ef0715365e2f186411b2d36c61588d509b5f15fc56046d5877e1b542fd412f87e604ba6d6c0f31b57036c168812e9b53036c0964da7884a0dfa6d2c5b305aa18f26d1c4df09b20c926cfc0f9052a17a46cf4d7581e235d26d0c5ef0c6d367e30e861b085612a4278852c8c4b17643124d9d85a232626cdc4110c4d366633e8d17985232f4372cd170dc9365e2d982d30c6d1c36200870c9b1b03fc09a4cb58566363465a4d959a6e179c30d4d9386ba0de26c8c4a90a55363e1ad842a8e0f03743834d8d8e46325c0924d8b8812195c2314d898812193c2314d878aa20e1a305c60b0855361665f845e9b0703540134d818bb2189a6bfc2d71a2935f61f1812c98eb102c26f8c75069d35ee25783249af30d641c14d77881210f42324d758bc20ab413c4d5b81f20a5408a40bd81aa02f267bc5e30c71328600486ea993305b41254c1d8092307263cc5e30c6d150e2a1863498eb0fbc2e84c2386aa13fc1be471d82da091238bc5ab0ba11c4601f80430795015e02b83f48e1f0c7466e470d886e118a383c0d7004d1c0e2fb8d5a89ef163c27b431987660c62225c44b19ed1a06225868081fb116407e47018c8e326237ec42d1941054624f81508deb050463c46ed892e31d2113c1871845048e228812282c705040b14145828a089a0b3c14102cd05ae0a0816a8373050c0dc41b7828606da0ddc143037506f60a181bc861b0c04186430f86020c3a188c30106210f0e1d883c2877f0ec41df4627889e189a08fc451023d049622881248c53113c3144625889e1892316c44f0c591b5e38886d68cc31c4433046cb8e221b2a346c7110d1919e638386788d471c3435146d98e2e1b62209c71d08251ae635c87028db71ae437a46d18d721b42336c6db0cd91ad638086b48cf71c0433d446f8e1e11ba32fc70f0cbd1ba638786fc88df1ba423746eb8dda11ba36bc6eb08dd104e36b84128db31b642094d298bc203c46944d73896e05a60a081689a67034c090c4510241338e201843f19c518ae227862a8b2311042c84cef826e33ba66bc14d19ad32361d98c8c98af00ec62b4c7d828631f263bc25d18ed04b622c812c986b053461a432186060c82193c303064d16061db858084e3052c13840bd877202f20adc14702b505e60a4817888d3114c234446788a6119a232c45308c9118e2298462879f0ecc1e743cb87660f2a1b2c30706c90c8e1818322864b0c0c192438588aa0e120e4c14b03910e1e22a8386870711541c1438988aa0e221c5c455071518f622b863c8c6b115c31a463988ae18e2119c14d046508d60a6823484630534118422d829a08b2117c14d045d2b060a68ac0826711640994bfb88b22fea097c459025d04c622c81308c6f115c31b463b88ae18ea693c2c71a4d0aee09b82ba9a2b178c6994cc3857a34522d6c5ad198530b60a58c2c980311646004d71862e0de26b7c04306f113562e785cd1a6e169426a4d6d817e044a6b5c0f31ad3036c168813588b204d26b3c4051acb16542e74d63865a0fd200bc017019134e62f38d39064935861ac837c9abf102c3268d3589b6172a2c8c3b30b3234d22a1c5990b22150a6aec50f1a31356e31185d90cba17fc26d85830ba1326e22b85a71935356616380db0491355e229843908c91b5636a87189aab169c3238d5388ae326e2f78c9a88bf112c22f4d5188a203340904d4f9a0203a2648cc9105c9179e2f385e5091135361308bd69a970b7c6a080e89a8f145c6a34d4987fe03a233fc67f0e1a1afc1704d478a1e12226a2c5510791333632085e3199934f62f182d71a791c6e38e844f0e36189a666c4571999350e32685e308ae169c6664cc98bc2113c15785a30c4d322666483d307a209e2606c45905aa32221e4c459014630321e0c3b107810c661e48ce3063214b2690c4511a4132c62768d18879b10141e645698ad218625fcc595116919962d385ce8013002436d866494a711446584a49819a039a372c45105662fe236ac6e50da91f6e5438a490302294a075c06500d21f6a071c0eb07a6038a69ec4571a79350668086be879b0ecc1e64ce38766338a645c3b3191534fe37386c505cd34f6320854f0c711c1638387049a770f8c1f985ce9a73146c30b4d378b52133c2e54d358632)) (q (ReplayFast.packedGroup 6 0xcbc6314e2d88ea38b277ac4f303910a5e14c82970a5d3bce77982b1055a257a779c98505662512773cee711e53bc607c85ef04f93bbe25584f10a513bb6028807296a72d4c59280e114753bae0b680d7848a092c06b8232823f033408f445184ca23ca1e7c4a909560f3a209c45108253ba62568c469dcf0ac449d4ee58962314a771c33307153b86221842a9dbf028401342c1858237fa6aecd5d0c391e1615d88e28f071e0c3c280268633100c18c4edd87c20f8c6ec4edb81f20a4c08b4857819a34a2426c2a70546252a424c849109a215a76cc287192534ae69582e29daf101c6544ed5818a031c0134ed3850e0a1445d49878a0e14244c34c798c8631e2768c2cd0bde3b3e07c82931c253b3607b81169d970c141da83f49d9307fc0fd863c9d8f07d40f9824a82ef05dc0bc4ec5883210a4089436181ee0d840444ec385560a9441a484d85462132754c4a506511cde2a88dce882703c420947358e6a1cdc0134e338aa2307a426c2a1054a2132714c4351c6502060408e28996b034c65a4bb789e63aa20bbc14902ed0abe15482ae934326845db4ec18bb232e204dc361013539ae2248e6a9cbf010472f4d93888e364a0a8c13f02a11bb601b86ec9d4b10047524d89887636222c8c4030b2132262ec82ab1911318e1d98c629d7f0a1c7194ebd87761e4a75dc3fd07f21eb272bc447022d2ec6224811696d7101472b4a87888e2ec23edca870fb6061c0c68b6a9d7317d42154bb186060c1c1bf4b978346056a543ca87176205fc5cb4eb785623ad63138eb387b604820a7c14f15b2076c5624e118bd218723d0c449060e0ed43cac0f90bd210aa3c9c303171a1d9a1cece0f1c221e4c1c6839d0f291e4e3d083930f253ac62f18457060e0ed422480f30855384618183071c21383e18183051c1d3abe202844307953ab620283ca9d57036c1254ea983c614b2753c6471b812e965d2852909de18d2752c437079537660b682c504951c862ca8cfa89b3134c26c4603881219242d38dd90c761c8431b45fd8bfa10343014cbf997e3322751c40d0822294a2a5c6890e4a18a22a2c54b0a8a122274cc1f30989277e4ef8e99141d3a860a6814b04fd13f627e8488844f05041134e9f98e2054a74ecccb09913a6e69f8bfc940f281c0e789de840f081c13f4e9983b227b274bcc7102c53a560788d509d1b137432e419f833e3a32749c45708a615cc32e4e858ae2088223fc1c3038205dc742817882ef11fc0bb80269d073a0c42f4e918562250a747c6a90972013c331816a8af715ec05981449d1b130402a81789d17139c0dc4e8989ca142a6bac5a31ae939e66388e789d0f10c46f7484985560aa415288489d0b006c244484f885a37ba157c2b3055e213a73ac04d1ce93a0e156896a9d0308f461f4e7f80fe06e273ec04d02d139ee27581b89cf3013c73a48938556224a73bc04f02cd39d625c81669ce714542444e7182ce39be26586db0d4139b601a8a449cd70a547284e638146349a5dbcbb7134e0e4c4de49a187460e5c1d489a0976f0e341ce89ae974b13b42944b8d880a11042ca8cdc8a3315241988382863b10fc1ac8519063a0dda04dc09b182d2dbe1a284a500860c9a5b4c4a10952172a528c043094a0d141924a4794a22e0c5b48183148d29465b7817d031229425b7ca6702fe2e9256fc441088a0ca2567c4ab095e186255ccab915be2edc0ec8ace95bf07340e78ade95732dbc5bf81d315712de65bc8b7d15ba07645e44b7996f2074c0e68ac896f3399c5c94ad995b22de456981d115792de60eb8e6295b32bac5c681cf17892b1656281d303b22de2562cad9039a2b122a3c5e30a8d39a61348bca9ccf2bbc0e78bc89ccb2a8c0e68a9e9cc707745b94e6184d62d3272fc1a302ad397625681588c7310dc20084668b33110428b85990c2d16c631c863b0b6233b272dc045079d396602280490795395e2218cdc9c0f381c22f45438c3a150c30d4ddf9cae14146ef4e579242395628388ba9c57110c7154e53829a052c13b875a9ca303e408b4e4f8266109c1f8838a9a13144c30e411b81aa046c5fd80f30262031c06c8d089c9b0e241c383f1084e04d2645c4031915392e07981168a87178c6ae85429b5f09f46d782769c93346431d411b888603cc08941118222106c08d4e478bb617fa68dc6371a3618e2722c3fd08bd332e36d86949977332c69946558caa32ea07dc5a3048d02f607d80bc81ab03545fd411581e60452721c4450a4e1872720c66d0de5147628e861c9c7f06fc13b4e3d8bd209ea71dc4250c7138e629c862a9c6f034406688329b0703646c14cf187c20f8c678412f88361064161812f1c6b0b0c31b4e338a06176c3004e31814604c2717c061069538b6240852c9c5703e414781149c53072410485ed0c79389e28486009c43389c71088e69c4f389c47c82ad108d389e15782b31069388671088d6802f002c00b4e25808a388e2588c46803b003400e80c89c430ac44194e1f808e0ca270ec40d08bd386e25f84bd07e9083610683849c3310b41e1420d841a0e0a705c4a31c15039e06880e69c2f340c22f4e1580fe06da709c1bf04f9379e07c8de6991b0c6c0638c8c9c23111428d83769c1f102c26d83489c1b14f43754cb1895232c2682c25b1a09382e25086189c13028c1c54e079a2e1b72702cac10231) (q (ReplayFast.packedGroup 6 0x19046064d1181e6112409b8299022d166622085991a22185a7c5c3a50756242a7c4c491044e0c3436586989f0f06b40394f858d1a054a602c0ff0bde3014675468788061a1a7c1c4f90391380622c80f31c013e061ed871a9eff16ac12e8dd89efb15342f18ea69ef7102421e84629ed33ab42cd4f6180820572797c0f302613c962f1843b0c86186a777c4490bd20a5430e4ebf9bf21872717c4410bc6185a70cc3b3076e166a164c2c90c0538162d9863c9b7f04e45fd4db3805612341b88d9f86760c326b8c2a91a3a3b02691c2a11a453596204864908cd048e15581229a53178c31f85591b81341632585a71bed322626b84d119d9048e65e8c29024525f64be82b10546266a4bec963055625f263dc4db0a3615da4e8c64d198121362188f248e1f165c202870e9093213442449c987ee38622d7c5af1b7d26e61b98eee88ff052423f49b7984e38124d9c4491b3d26be2188c88930310d475f496d87320ebc1d589ae92a73cbc1bc42c18b4e192c160480d9b6618ea3fcc313191a322c2018d93017e03146358e2f01c91e2e7b0878b0ff23da46f785e1056210c42168399101a1fbc63d8313171a206a406c3ed075e1c8c31485351e9a27244e887ff8b2a338a3fccf61023a116c09e878b0ff20ebc1d589b88ff335d46f78431085a0eac3ff88090ff220344a3c4051a091ffe1d58def085a10c46ba80cd075e34a44a989b3136e167412d84050ca235923c5cf61038e25b447c81c70f160ebc3ff478b9ef6047422d813d038e111c15983af12f21e343c5894713020d646098f4d04b616ac5fe85350dba3dcc14f809d0416092c6b887069ef7071c63d8979875e0e644bc496d838e3d844b64d058ca21654682496d875e0eac4b64eb781e232f461485e11d6d081e103827a9ef315646e94f1f9e3e1b9a7bbc28305c532761558c9c8247048c092841107b13dd607c829319c9374e1668dd289bb13742e9471b8e361aea7b9cc29197a18a431584111d653dc62be84b10b35387615586bb0d86112c65e8cdb1c3a0f627b3c25d1ecd3dbe2d485d29137019c44d4f6d8ca21c827b5c4d10ba53d8e68180e49eb712a42cd4ec78bb21802750c5e91a5d37f61dc83b70461199632385a70cca172c26e826099f3336c78a4c1988b60b6c09e43c38cfa340461486e1078526ae60982051e9919560328f6287db336c64b83c39c8a103c6a842b387fa033415985a31c0e3a8c2078278838f37f422d811d027a071c32887210fde0fdc5fe8c191eb5071e6fe811d08b604f42f482950caa03e47508447056a09f40e386510e4233e42c18f6b04b616ac76383e307d20fb42e987a10856164c1ac8f0d09a202fc1e1842d13550f0e1fe80cd1c8a1b7c37086d31a020f0c0728067121d3dae2f4829501f209ec2be8ac11e191c0e660840b0e053d9e2d584dd1dba1742674c40519d137f67b0811d08b604f47b58f670dc234041fe80cd075e0a3c07c8447042e37f44464f6b875e1fca7b4c3af127d3d9e1fe83af1e2a24f27b2c3af11c537f60328dfd01c93d8e12a80e88dd716142c386ea9ec3047422d821b02793d7e066812499430ff478a453d885a246a04ac0950a7a3282541c0a7150502261ae80889ebb149c0f84e01876a38027adcf0d19f602fc2c18e189eb32df45ce81d715913d5e2188c8e9eab0a242828f538bb610c478a8c15982a180278dc3591e360e2a792c5db0a0a3c924aec3af073225727a8c28b05cd14661ac8386863b0ecc22a83590a320c72692c4551a491cde1ac873698f70d6463d4edf813a3b7a7a7c6cb0de135be6b781189e9b0d646e74cfd8a36358218ec31d19f9343e24483531a1d31ee2238c7a8787111c1df83c3061202fc782cf0506f13d2e1698ec904953d2625583289e8f03e47504f4583a22d0a427c84f12613d0e14282e29e831a041714d7b850a23e235cc6b90d41224e151889287970f2c6bd8ce69e7f375c3614f3d85460aac47c4f3b808a055a79cc14d02920932426c2ab109925be15182ab12dd3cde0a6814b04ed3cd60228ee49e67106431b4f31895612a466e4f2f895614aa796c2ad14a53cae23d852a935726ac1d48393139126ae4d98397135509c627982709adf111c2138d6f18353ca621381169e4f12142954f258512180263dc31306f1016e02d8c7a94a710c45294dc99b920de2791c2a701a63482790c46f0e113c1e2f78f069e3f1b141714f1d85160b8a388cd4105cd012e18f804a8d0f0c6c025c7111cb2012a090c68702413c6e1f2842a9e330c4c1a64ef78626322c6c98ef69bcf0b346f34ef7991a3bdc76a4f178a3e0df278ac43108bd3c1e2a78f069e270a8c15388d69d230acc7484d638b6a358a788c5b30592374a786c4491e19147614d851c9e1f0b147674f0d81f20a5408c4e27886a0a2c7134c09852a302268fc0f10546347c09144fb89f60d9267ec353085510062008cfc98d70c146354f0b895612841a44f098d7e0b92783c5b305a618f26ffc5b305a637fa76bced711f525ae2ec85db12d533d61118cf48e2b1af420887149abb178c3208d5d19993c1621381188a3b178c320851c9e0703dc2154ef78e0e3bda75cc48709060c1c75c4f0180d21f426ddc0491b753bfe0228c528d6312a45db423f8d620acc11f4ee9808a3ba277ec0b904653bee23c84850a593be607b81c89def) (ReplayFast.packedGroup 6 0x38b226ac441080a165426a4ab38062367a558c01b004a037c7654aad8cfe344a555c5a7081632242e94aa99f5a293a552c5a70c7637d431b4aa180d6352254dc03f01912a362248405171a16541e68d370b9612946af80c71a7128de1fe865581a2195218ec43f0639284e5c6859508822b3c6ca490f826e0afc08d4133826604c41f984291c691ba672e86ef0c311b2676988aa8a8711042f185428cbf340c073456b89da15ac6c8457b89da15ac296400b954a15ec0eb8a9f001615ec0eb8b3d1555002e2bd81d7154a2a7c005857b03ae2ab429fc1cb1f55002e552857b03ae2a7c005833b121e15ec0eb8fa91425002e2bd890f146e2c0c24b81d709ce13fc0e5865f02ae3ea40ac8ab300160114509847115362d3c364869707021ba41138aa103f607fc0fe817915522ac45468da90abe12d429f807f156a06f417a82a518d92c0e2bd81d7154a2a7a551c237046128de2bd81d7154a28dc0188a9f03ae068c5094a37946e12dc2bd81d716062a9451b84b7096a2c8a51bca370af6075c5518b03832a2a82551caa5154628dc58181fd165d2a8e0bd8aa30af6075c5528c2b1542065454f4b23965e07fc59b4aa3892e1a647ee86a0946f05ec51b857b03ae2a9450981a3153d28de25b833b0062125c7c482270a0e39ba487c4ff0b3515ee5a98b4116922d144878aa5166213fc0e5865f03422d2c24b833502ae0564005804500822a8c23884a7164628dc1b88b47077a2d3c36486ad16962d740c38b3b02f208dc121857b167d2d764428ce311112d4e5528b3103962d4c0ab8159008a01042538b23146e2d1c0c780e10f952d4e5528b3109fe197c5528b311692068c487824f18e92d3e01d8c6696932a945988b3d83963072487caa51662072c4878c1d1689243e5528b31167a243c0d081a5168e28dc19d830916923964551490f954a2cc40e5890f1f562d1a487caa51662072c79d8b3d146e2a9459881cb18622d1419d8b2315460dc40ab86ef16960ef4487890b087e396a5a4cb23146e2d0407087e8967b2a945988b258396397a552c1d103ba2a8a0b3ce9f02cd28ee02980728cdf060425b804f1ce119ae0cd8d0c8cbf072c3778e251c4605ec0148049008219ac51d8fab032a06843378b49164a2d7464c8b5f16a62cf40a1807d060212dc026806d0cd21a5c32f8e7d016608dc0af8b4e8cdf075c5918b45168e2d0459d833b1b66038402686d10cde01b2335c17b03962a6c5578aab14263eac0ca81a1092e2ab45508aa5067612dc02680e100da19ac3378fdd8d961b6c18685070995166e2cd8aa7154607545574f6996622cd40ea8b329e8b3da40ed8f449ed32d240e68b56990f15c46434a3b9476075c51b4b9780822e5a7a7c0431bb52d0e7a78b3103b22d0a7a7c1d3039e2cca720c4cd1c8201b272cc1cb17ee122c25681cb1f5600ac022815702f6065472c81d716be2d7464c8b3d096e133437886cb011a0c3272ccb49168e2d1459d8db3067612dc7a74c9996be0cec5ae459b8b362d240e98b568b37077c0eb8b42878b2fdc711859b1ed20f1472c4075866a01d238fc57f04650f5e2d58c9887ab0aac7b9427987ae0f5413c43d98e3e1a0c2f083d919453f6e1558f731a613f6605189269faf0f440744fd59daa0f3272dc0491cb53f4e6c183f49fa30aac75b828719c13f3e078828702411476224851c9c7710b421889328c2f11041d983cd0b2a2e3430b804718aa376a6a0cd4101c5203671d880c9f9b137c7e14f1b888a3c6a6dbcdb71b853f2e20484649e1334047844fc9819a300e12b8c029f8f03c45294fc588e212ec2cd85ca9f87102c1a84edb888e3b6a75fc4491d7d3cce2d38f331ac93f060a681490489367e2488d9e9cc312e42758e609f7f06bc2704a21806228827dec2cf1a293eee38085769f730b5c051863d084a10a41c583f10269321661684f3190a07227dbc4e700fa023c7dacc4503713ece0a6814b05013cae1db82328e171c2c0474e1b88e23caa25ec4bd1c360d0c7d8c405064d320e27085ab19053ebe20284411f31300e03283f918063a527d6c18903062d9a7d5c1a50d490c3e016848f06760ef41878f4f9e9e133273cc1a11cf13ea60f48e5e9cdb12640ee8e6c9f4f0ff41234cf999f21c621b2c0a306c93c8679f82e29baf0f446eb458b9e42162a6a9c5a70c92354a6c7cd8f09113e9609c8bfe9f47102432784669f431024233c43d0272119a380c7010bd63a9a691c43107fa3cfc6914f9f85a6180a7cec2d31a29387635d8e1d0d0232f46cdc3d11b353e6e06d8dbe98970b446254f998c3617342e784bd0bcd33ce1298cf29f2f2fac5c981d117913e5605a80c89be737cc31e4f0185563dcc6704d2b9a56260262cc4a10b991bd662c86f48c77169c31d44fd876a0edc20f842109f9226e644863c90132024032889a90133c044044e7f89ce39fa742c1cb0a5911ee23d84e09cf307a40ac41bb89ce06ea02ec4c100be05e402e83f4985f30bc0aa4ad99cf2054a0f6c1ed1d092b1600a800d00e52ade56c8ac503be075455b4f938ac23a227c8c49302a53e3e0be81529cc3059c00281b89a47094c69140e784a6039a689c3ff1a2538c615f8e309897036c0518b5181e604d211fc5a3047d18565ad8e6116a106de0db8c4b187d182e30a860a9f1b15f41174f17888e0d6478b4c0d8bc6)))) (q (q (ReplayFast.packedGroup 6 0x40268f8f1f22275c24f89fd16de27ea0a2c9f9047a05f461f89f9047a05f4236816113e20514003816282c30f9c12783e902c2092c6fe474785fa281235cc6b90a811d162548e188e830eac1d789a68e7b0ecc770473b874e0ebc4d2463387de18cc1c147398556387239ac2cf180900c60188f888ccf193433344378cae10da099c2c302651ca63268c7a80430084394472b80c2288227dc6491e6509c624d8b4e83cf079c1384087810e13ea387c43f0e1d025629d80948e07196438146218832188211fc0d3047d1ca600f8de48c5f0aac74845f181e210c41438f408b5f05d4125444d8be216ba1dac0e100d90e4e22384430651001603e870a800700140018e9714890e3e5c1818716c9012e21f804a82b329bc0bf8b8482af05640ab8473001a072206fc1f7167d00962ac8fb880370b5c2ac80a3101a3ee43178df28027004c1c787328027004c3b0865b0725004e06f87630026006c012879107362d7c3c6402580361cac3bd401b8726114c06f8763004a006c3ae83b50f421eea1dac73f1a3a0e443d3401b804a0e4c06f876300361e3439f83910f11006e2ec82ab0c460e4c0098d3101960e3c3b180210036029404981250d121c9431482c51642195c226402587361d8a009c3930ec6004c012802100360ed4394839b0f051cae6a983928e531cfc1c8877c876b0e4c1c780df0e521cac1da8d890f1d0ed63c882a708a60ed42fb8ec10e46325c21e8eb901da34ca395c40908a6169c55847298726354c1c987630e5234741cd83950f76383c3ce47298ef63b043918c97054e034c3b1809302490e3e1c7876f02721d8c1cd843d18421dca2e3c0ff051e04dc08b4483887e3ab2226c7730a721dea1ecc53916890e765ce8b01039e2f3206fc0df07271dbc1c7c3990ec5047e078811e829f053c55b43578c9618ea185c2030c6d037e06f865b0ec1037e06f872884f3311474540df8b8e0e4c185877b054a0a1c2ed8cf301be09e41ab80f114a61dba1abc287054a1cec1fe839c84f30ed41c985f704c6171c2298763087a3ae4076830b0ef60a1c2ed844d0026006c2418357086a0e3c13c873d0cae1374610872b00e6041c0328a7c84f30a941ec82790db1120e1c985c70ec60c2c241877a81bf004c01280210036037c39a859d10ad120e2418fd10e71120e241873f8812195c60544839fa21cf429c8b468617121c2e3826309060e4c2fb85f50ec6380421e844706161ee41c687a88617171c243826309060e4c2fb85f51c02110c21e8447050e176c18182a50e7e1eb43d28cf30f023384205879906160b446d6810f17b51cfe152848704c6120c2fb85f51c02110c21e8ebb050e0e7678f8f1487271d8c2e382630906121c3a283930e7e17d4700843d088e1edc1c687a687271d14399876306062e343a082a50e8e1ddc1c9879717fa1b7465e8793073a1e6a1c9c3930ec51dde3a087470ec63e8c1ca87988e8f3e8c2058ce10ede0c0c5c682a50ec60e743a3872319b62ff41cb87ae8e8f33243c988e28e831d142e387410f7a2a1c7d187b917fa1b9c36287468eb3097459b47478b8e3e8c3dc874705421e1c670840b07561e7a3a3c5c705ca093c12982570f0e2cdc3a347458ec6171c1518cd518521a2436e87250eee1d143ac87930f722ff43d947938bc214e4314475999aa30a436e87770e8a1dbc5fe87b1073a1eba3a2c7630b8e1dec20484530eee33543448725054604742f08d750c521e4c29c8ab10eb2362415180cd0f76137460187448eef0c0c5c68776950f0c0c3d98b8d0f791e4e2ce85ab0f0e0a9431347598f261ec22e3c7590b8e1d9e06682a31f9d171e2e3873281bf004c01280210036037c68687670e6a348c39d4767850e0a8c0788c9314a6094c3c047598b8e169c22b802500362a1c06f8ab11a1a10143ac82a10ece1cfc3db87b101e232ea3b3c2a108ae0c1c1da85e3089210ac3b780ed0e6632ec3b34a879f3a1dda2e3c7630e86171c75883990f6d1dfe16a8d148b8f1d0c3b782870ec6171c21985db17fa1b7c652860109fe1dfc2d380791eca334c2058a87134101e62d380788eff1d0c69c877e80f3191c03c477f9d621dda3a1c4090c92119a2e3c5c71f4235243a18eb10f611d0e3d685a71a461dfc669840b07261e5a2e3cd490b4e18fc32487b10f5a3aec1438d231e2a1dfc3738cd30d8a171c59b87431b23095c1734d499b2219242d3840519a60c0c5c68d489b23169c2028cd3080a0c0c5c684671a931ddc3ac8d399a461dba698c5ab1a19347622987a09a1b114c2048eca835706ac7b04d039e8a3da2670c5ab19a7116406d8eca996f05b411049898546262264ccc4d19bd32260f08b968ccf3af43334a139e2a0f446c04667880a284a0a0c1410972199a546c64d15190ffe06883fe836f12dc0db4c758b2a186a1ffc06707fe094c638cf0901d131b66c488ba98cf04e441544dd8b56097426e4aab857a16cc12d864b155618da040c0810c290f561ea8cb698b716cc7a54b5f8c8e37fa5aec2a91a2e094c69844dd8812195c26e4b539d6e33825a5c405186d2d2632d88ac968f176414382a5168b34743144b4198e2089a59fc2bf1e5d2cde06d85ab1b3910de20486c709b6330421b85cd07de2cda59dc3ff19a52cde1a48fc3166312bc7014b2f8b52133c2e94b23817e0442581c5e518b6) (q (ReplayFast.packedGroup 6 0x27a216ec58d0b0109c625283431f620fd2124c43f1a49090620283f48477176465a421d894e069427041ef895a07bc5fb41ed94e229641358a5e83d317ac2f68ccf1c9106a65ef8bcf04d62f220b0c161149d069e7988528833310140cc85970b9506760788f2c833312942518cdc82eb3194789883482c305845d44169891205d406b416392a614ba0b0c18d16cd057e1dc8f2a828b3acc6c0413f8596371a061c5e1054a0b846578dd70d8500e624c8c2f0a1500be24e8154805b01040d38072800f06a40ae40018002279c1db83b9000e275c01681e913b227d401781a1043a27cc01c823308d6058a01cc00713ae00044f3802d13b207a4211842108d609f2017c00113ce00b40f4842308420edc1dc8039005e08cc118824104f900be00089e7005a07a44fa89f10842108c13f803903d627fc4ec841f082a1a6c4fd837f06e223b4017826511fa0bac4fc402f882a107c34d837f084610841438921005e187a01cc00113ce00b40f589ff03d227d421084150072280c30f85f9111e00044f3802d03d627cc00389d7028e060c0c789ef13fa130425381ff09f900e600089e7005a07a42118415005f3cd408c402d8002279c01786ef000e275c00089e7005e38944f1802d02f606540d081a513de27cc4fe804d096e00e44fd833b076a19a434b8169046e08ec0af89f08073000460e89e6805f00044f383e707ba280c0178039034206942e8403980023cec4f3402f8002279c2118415005e27cc01c89fd094e39e408c403993c600044f3802f13e6068461889fb077a0f941ee8007098e0d3c4eb83b3101100be00389d713c600b400089e707660384017817b032a06944f789fd009a12dc247830f13f6310419a8e40805f001c4eb80e10002279c0a38421083e0ecc1f283e7186227ec1de87d10306063c4f789fd094e07f426081ff1d920514500838b1042207c29c8814800f00044f38e5f0002279c0038423082a07a408c400780820ecc1dc80c880030ecc1dc802f00022a6c4f14001833204fc0e5803902c227f424981550d161a5c017800113e6001c4fd80c313de06b40b089fd096e06040ce8e7713c1067601780431dd9030e0178043099102ce2498181096e132a003c13f039600e40b089fd0926055434986cf0d2219ec3458697005e00044f983b707720ef4138833500ee05ec0ce89ef0186001c0598d73154627c20a9c33500ed05162b8856d09f900be50289d7005e04fc0e5800113e605140a98a45093a124c50185c113f9054e345869702a602ac4f04153840a07f45008e7513dd05164eb8001028a27ca09fc00113e62814124813f13ae05160c68612827f0514124817b02a628140f68199093a04fc11085730aea194c4fe84b503020dac4f7804308d909260a28a0503da00044f985c513fa0b7411081ad032e275c12489ee85bb054c32b8a0482a700044f982dd032e27bc0d789fd0c22275c0cc849d005e0ddc5a0815285bb281416e83770a01184e2e289fc8c230ddc16e8a05000227cc0d6850190f627640ee81d913fe18444fa437785ba28140f681990b06108420a817b02c20ddc30f857304410dde16e8a050c2227fc0cc841f076610544fe8181031a27bc4eb837713c6132402189d913f60dfc0ee83bd06e22332264c00113e6015602a8f8688db0154039437787660ee454d42dd940a066400089f30b8a27f425a82dd13fe11b42b28377030206344f789d700aa010c7c34377893a0dda236c2dd000227cc50285c513fa12d40cc849d027e27ec01e836a86ef3a74236436b93f60c044ff89fd083e0ecc1f2841507ba0d241bb833706d626a4465830d1346140436786ea85bb00044f981ed140a17144fe81450ae6197429782dd06ce13244fd800113e612d40cc849d0d1a1b3c37984cd066a0cec30989d68d1b2acc18689d7066a184e0d68076899328142b982dd028a12d40cc849d095614ac2768a010ac613247c286f0896b12dc25a89ef03fe2802236ce6d13b10b7621083e703023b244f74031867600c20f6c00103da27ca124cb411f2107b617c89e483330664501419f8846105408c4199800227cc2df8a0482c3281400085c513e50006000874713c900060b089f5000227bc0fd89f905ba108c210827d07d207f409a89e107ca107c0ff838b14020f9c76483b70772058c11a816d0332209442d885f031614e44fe8a050aea21720ccc09312f9058e4fc82dd049e0f9c1f489f10492099411c894282c327940b189d70d1a278c01c800113de093c0ff82f3140206644fe849303163e4425a86950db611b40b089ff0abe13220ccc19903fe0524211842107660fa42608b6f033e07f40f68c5b13f613f40fd84a313f204d450183bd120220fc155893488db093c1f383dd0ba1058e4ec80a713c200040fe89ee82c3184c3a2400180020ecc0b0849f092627ec4fe8b6f08da27620b0c001040205f40b0816313f600f44f08ad91402080c000468d82162792236c9d708d7029c10089e082c727640be846b0086058a235c9d90d2a1b6c20f83b3082a11ac4fe84b7099a0cd46e4832288d70ecc5b78163815a275a0b0c16302c100060008163893a124c50189fd0b7a2812000c0010d321a340b0cf8f028b00d44ec400193f208f40be83b3028a1ab434580011ae605a44fe846b1f1e00f401789fb16de275a000c17d0766) (ReplayFast.packedGroup 6 0xdbc1b68beb1e9e2f8a121c77d163908de12182608413082458e41b7847a35ca001cf7b000501ae5c9806983ba2bba001c1b7073e01ac07c82ad058e036c6938f37086e086403482151e6e08dc1318a0d141e07f40fb8bad179216ac26d840b0b962f9c6b186ef19662e4c24584a903021e8400142ad855a06de1cf806b036e398c3cd41b780d60e7c1b4879b01f20b2c05181bf180206da1cfc6f3073d1cee3f8825311c11bce10d88cc873f01ac1b4821311990da65068a0f13660da2035c06b0de601ac1cf873b0eba0b445ef821b0f3224ec15288f28f3308543cc475d873e0ab610a821904361e643ae8d4c80d301a403b8a7d00ca0ab23ccc98f115a0234577473b80d601e41cf406980ee1f4c0348a7c8443072c110439f80d60e7c379c13916b10e7e3cd806b126e0e7c62586f2873f0e7c3de46f38f4a1bcc403879917be080c1e4439f873e1cea403c3a7131d1e663cc89850542257a3d2c0f300351e6e3cd89c10722272a3cdc3a70f491bce09b8b5880d71e6c10d806a855b019c44e406980d2202a035c06b055a362446646e3819a0ae607886e2855b235415682b90de51ff66ba88e285730ae45ef8ee710811bce5ac88411de61bca3e0c2b904b60bfa21ac1ff17590ab66fd806b96b201ac3cd813b10ea0e9c433406b8f3601ac1568b5886d314bc42f8bea855b04ec15689d5074e270a156c2ad13820e442d38df713950ab615683a712e10ab650582ad086a140c7148beb0e26104c2d38ba509560da45f142ad855a1ef23d2c39b13750ab63d287a31556255c15686f28f7b0eb44d2479b9ef62332035c94500d6233a3cbc4351d8d01ae3cd8beb0a5e072c21e821113222f7c363807714fa01ac3e087bd054a20a403287968f7b1ef442847c1902a1f02035c7fd112625bc155806b0f2d1ff640a880705621ff23cdc79b0f862f7c0fa89910f8f2f240eb8aee8f87214c4348989133d1e6e3e188250a0e14143cd47c392fa26445ef87c704221f0a3e3cc6d0a06217441747c380ee29f443c87c30a06218c03387c68f87218403387c290f32174281899d128121764a98995054625da429c85d10f20a94429486985560ac44b3479b924625d43cd8868933b0ac4155896893230b640fa8203040207ec11b8bc917da2c745d68e8f18f925f621e86c692a70aac1588960928b233c46ac13b16b1233e46688cf042614ba467c8cd17d6084c42fc85f13aa39544e148cd827a2d62465c4050f59217e42f88d50a06233a44dc475090214aa296c4ab0a5922565708b81039e2ef23c9cb570f262cca296cc550a59217e2828509138116d6798879e8b5f16d42d74825904a14142838992904b2674284899090432e3c57681cf178d14b6626852c903f019443f481580ce019444a480d85f60be45ac48099bbe22e2400c2bf1c62028c72741ab835629f23e6c543118d04fe07f813e8283050435046538ca6190c49f47bd80ce01a43e645f1854617c223bc6470f790d0e2468342886f0c1423b42818bde0a02187c371061d0b762d282dc812f1cfc21b4021802a008204ac09701291f4616d8220897b11c425e47c98b2a3eba3dec6111f751eee2d3889a878b12c41e2466f892619ba3dccb030c311ede22a8f1a8f630a8c7e4479790020a8c3e4410382060d74687464185ae07a22c8cd830b21121e2d9802488ef11dc24387968a8719042a1438b860a0c1c1c541e983d2346a371c2a302411a463b08dd28c270aa4348459980ca095c074459181fe0b2c3d844418b2a101469b84410dc62e3418183cd0ef2245c30985910b311ece2a68ea68f633ecc6e347af86a6363a3d6c3b31e62313a3d4c38500251e9e26d8f188f4307445f5479f989a14aa3cec5351e011e6e1558b528f070aa43c1475d8eba23823ccc2a9054a25123cbc545060e3824009479383ba2a9a29dc75911150026004853b1c191e461d689108f1f11146e6478d854a3d0a2c5c2530b151e263ac882a8f0f095c43d4783854a235a3c0c0ff0596384a3bec1f717911dee65f8bfc8cd7128433547778a4a39ca388c2530e22039a118cc0104611dce2d982d51d551dbe67582cf07e63632140c2cf01fe0a023b1cca71e291d862ac8013199d1d76128888a8cff094c33f80e68e8f034412982a91a950ffe15483fe8e8b1094213827a8de70bf41768bde892b0a9414384948dd71064212837887170e2c00946ad80ee29ba34ac5a70c79162e15483fd05c233cc2068f3e892b176421883fd193e3c5412386dd0dbe167c2d08cbd194a18a4763849509ca162a348ccb904a63242346c25700ca0b8c65786bf07b60f446a7467b8cf61a345c581df15851a360ed81dd15d119ee57d8b9503b22f92334c181149918e60a5814d18b9164e2c986188c6f095c3f146138a2e146c5c68cff008e357c6ed427f8bd209fa308c305060e0e0c0094291852238422a8c49f15b115162a880130a8916662f385988b8322f44558d75105515d635285cc8a0316ac69d824a89fb133c2c944c985ea0bcc5b044b581f209f2253c639019106de13b8c7304f9000e00181b68933169c31b4469887a11a2235c5e30c7e1872211c5ef05010ef617186bb0d8632f466d8a12876b042c5fd43778816169c3238d3486d71124604434f81b60b446e3425f84be13642e643438abe3a22187c497006e0c32175c1cf03a6))) (q (ReplayFast.packedGroup 6 0x3a0c4a84485876616d2157c62f055e212a090c5051e3a04842078714889f114c1ac8d6102c613b43678c4c87b30ec4219844e828b10f436c81450cae192449f86830bee0a0c423848511f20a4c28183d9073624b2281c93f074e248a242c2b9019a1fda1ecc0f9087a114c1ac8d6106f2058c18184850da1051621e86d90506195c34183d90526140c2fb86b9028a0aac3988733052603e421e84530da21bce1d3883a828b0a4c07c85d9087a17dc229828305c62d1435d86bd0a6a30a465e8ca5028a20ac39987311c4e1b4441d41459b020f6c2fb8145024a103c0488ec70a32377a35cc6b905560e6c41e46b98bb20b8c5a286bb0d7a14e46148ca5107a22cc3f68d510a0a103c76345038bb2210c45c82ab05c62d1435d86bd0a6a30a465e8ca51b02389c1ed891f024a0244049851912510f6634183d90d720a0c09c84091aae1bcc2818d711a1634ac46e46f3853e3e6c3c1450391da0b8c28186bd194a1e5a1eccec30d721a0c2ec828307b21bcc7e882e3168a1af429a8ca51c5220ec7a683ad10711bce76185d90fca20d406682e3168a048435e840f194a158476343d99d86176437983d91fa220f2379c39b11dd1ae634186570bb20a0c37986b90fe51bce341865710863f4447a4423859a108a341c64f0d061b9621e86d982723f2a366c1cb05391ae66798d0b11c51a0e32486830d72250436688448da30d646b083791136386c0b184ab0f5e13b4367c3e51af11b3614182ab1e020e6c17185350d7630a47af83a70122248428c892a8d73195c49e46838c9e1fd2227c0f10562113c2ec82831aa23adc34187130db2308c76346a5994a389a33bc43d027236fc1f184648ce710f409c8d7d08c919be05680ab152518d658781cf160d18ce3198a1c845b0f7c1f78b68817702ec11645818bce1604289463394b2073c5214307888e3c12182c305060e1ea22bbc3f1098915b622487948a172ec47358ef88917111c6b7436d86da0442198c4491bf2186a175c3830c660cc4372400180020bac4ed447d8b1a1ee221bc4a918b110d65c58ae9039e2f0a20dcb87177e073c572439f96862a9a1b6c11901e604f202bc0ad15c9014e029805686d328e40568aa68617169c1858dc0868710646d343258836372a187cdc304063452186ca5914ee075c50e42ad855a2aa45d142ad855a05fc7d68b80855b290c0be8a60843f12cc0248c53043e311a13cc27917c20cf45394279866e0ce453a42419e760be4088416184820582121cb19152a07745834241848206040c38a4284832e2c53a817f175108d61d98240844f11f47e2420988b23f4a0ffcd830269054613a857f04690156052805518a101ae1f384210c69016607a80c880ab0164052403d866a0c92015c4b90d7239d2001c02b044e01ac015800306ce2e4c0a8817b041229f40ff8bad03022f9c6308335068a2f8c02a803d093e0c345e486d10cee2bbc10ec1cf055908265c9817f086905465c9802b00d6000c1b3836914fa01545e48aef006a073c15686730d1e29140a8849317c62f9c0d8834518c100ae001836717d600ac5f3848d15de090c104817b06d229f41bd8565096630c46448eff03960db45e4420980d62fac0158be715de07fc5d684b703fe2eb41028b1d03f22f24059c4e703ae1bd2015cbeb00d6000c2b684bb15de090c10e820900d607e45e481d700fa000c1b3802b0165090e0018aef17d60d9c5c981dd04f1082653e834506f501ae0358209044f15dc1cf420984122e4c02a8e6684132e4c5f6800306ce01545778bc9048606ae2758fb5055901ae0d582090396397c0358bea841306ac5f587c714fa122c57741ab97da2fac001836703562f9c1a186f70df20e043668209044e29f40d18041061e2f2463e8eed16390c3e0d18c8903c212c42598bef17c6315c79d8b2c844f2fb4001836706861bec33a86f70d2e0c3c1138bac861f000c1b381f317922bbc03e802b011d08265f6800306ce0d0c37b83810d2e2e4c1048bc918fa2c740fe8bad03023982156c03518d10826001836706861be43478b9303e62eb40c08e6d15dd06ae5f582ad03562bbc0018367005608240d281e10d490ab65f5800306ce2e4c5778279806a0154104cfb7179102ce13c808e80ab1bcc577400384122f8c05984ab073e0c3c1048be3073e29445f382ad016612ac19a8aef1726000c0e581cf0af62f245f681f70ac62c740f9866f1759000e1048be3073e29445f380430006124c5778035048610dc339868f148a062c0c08bd700aa2eb221bc3a5011d02ce1048be3055a0cd41cf8a510166068c34d436d80fa139c596850b006630ea059cbe717d615945778b9301662eb40548436816706040598ccb1cd908261b6839f04122fac2bbc4ad061f07ac5cb4209855a0cd4577836f0412075c3854209861e1b3c37d84970aee3e4c03e807b17da08245e4436d95de2e4c1b681cf0e172f24379c1f701522c721b6caef055a090c5c9849f066a0db42bbc0370e160c32245c1f7014e2c7221bc1fd16390ab61cf848b1e9e2f8c1cf8aef086e122c156857117ce090c01b8337092202a41868b1d0da207dc2bb867717922e4c0e7808e891710dc1cf848b15dd15de0d180768917122c2bb80a9040a2c72245c1b100ed10de1cf8aef00060ab43a0424380fa01ec121439f94fa0da60568aee855b) (q (ReplayFast.packedGroup 6 0x22ec04a803b116a188c092845b027a251c7b685c111510c7609286230bee10c42ec831d115a0e2c2c1878b07aa391436f8ca5043620242fd43d5824a0e943ee438b807622d4221840519ce02fc18e88ad024a10c43ea877d00ca085c43d431d824a025460c4303905602563ea8095007622d43a58247826e03cc7188013121d025604a803b116a091c45d88ab0b2a2e34079845908860ecc390836b0bd219342964247915a04941fe80f30bee176412385830d4a1b243a5874d007622d409283af07320e9445c88b3063a22c2123c03b116a101445680f308862dac6738303008e031412380db0fc22ffc163810b1e6e371a123c12507fa3c5436e8cbd1d8222a204ac8ad024a0ff401d88b50c46116c13185e1054a101404a88bb0d9210c412386a5018616742c1824f18fe20442e74095807622d42f088ad01e62e341e68303008e03143a58613069e22a201dc77b012a00ec5ff8539115a04941fb842d08be1b7465e838b0fae3b042e3438b8ef6025401d8bff107900ee01d882a812b025401d882b024a0fdc216845f0dba32f466480f30ef636ac4544095824a00ec3bd8539115a20b407987d9105236ac45f403b824a10b46f788ab024a0fdc2168539115a117c36f86d307aa1dec01d85d90bbe177445d8d5b017e1bf41e085830602126c67d864d0e92162445c846f0e1100ee09283f7085a381c4548539115a0aac092840f1eee04941fb842d0a7222b422f86dd197a0aac01d8583012a1d2c313859d07aa14d40918091081e0b9407c838b115a0b142f98c8101df113476e870a812b14e44568125081e0aac12e87c8807714e445682ab024a0fdc216845f0dba32f4313859f0b42327407786df194a1b4c09183d50ef627241df80bf0076356c45d85fb0e92139424b8301012a1b5c37f85610a8116be16285af19651dee3ea877b107b049429c88ad115220a61fb842d08be1b9c36282a91031209612b83f7085a117c37386c505520b92400c87b04ae049451b806505ca22fc074829f01963634051839911811f860928c4b0fbf0e6446247c990f631fc172477b8ef6312c459839902491dee092853908b604f229cc2db1bba1f54092842d0a7237bc455828f042e21ec0328b230ef914e629c82bb1055171e73588ba8a7322a409283f7085a381c415877b0a72171c45d45398f921b7465e88a90b46189429a882510021f7c29c87e0904b22a43e486e11a02049410b8a3710f51f265fe81248ef71e1c3bd821b118d1dee454877b02491e1e1d7812481d721ec03b80eb1479049645b812516911a2621e81071ca104963ea88b70f9231b42ec8829116e20bc45c839b116620f441287c9116e31b47e8884b024a0eb44614125904a03343e482ab116e1a2409280910a32304429a83f11fb63dfc3c34689904a1f2415588b718da176461486890d761c94172862904ae14d443d8d7907e23dfa41ec8250f9222dc63682ab0bb220f4424884b874e22c2424cc131e9a024429a854b1ebd20f61cd88b2905f10f46c54825916e319c412882a9053184c4544825916e041c21e8e4a81ab035404f8f2e8f9322f43ea87c9115a22dc41281391aa631b4414882b1db222aa414c24f04a61d2c3a68f9f1151209621e8d648f93196c45b45c78892171a328c3030ca22b3c3e4481984a60b9240acc8d18d6318a2c8c1c50b2120462e88e8d10f520367cb880d173a07545be480d839a076c5e6480b951205fc5d948078ac615845ca8baf02fe2a123e9c28510fd1f1e50389ec8f7b1ef454781df16111ef60ed81d915311ee63dc81db03b22aba3dcca9f03be2cd21adc35b06f90e7e5a18e65073d077659c8b6103ba2ad23d7c4171e5108be7c68d07045d1ea62f38d0882d33f040b44189974e29540c48b6c8f43134c7b7479b8b52102c7b5479982fa292a29ec42f0a791e5e6cc8654825f03cc325812f022d1e567348bd08f07071c76d477d87fa03347b18e448ec7160c352475d89da156a3a0c83510661be44234739927e345c4714733840a1ca238ac2c71e6d1c4e6a288fe85df0bbc4064703944a2b8c0c78afc84930ecc124438d8e060e8c1c6470390220e5c4074229845202f22b4c5e30c7e370c30d85690b9917961518f4285bb179416e4441820e3c9204bc0970e05040e00f810283af1934220400583ae0012385c4d90ba1027e0518013013d17ce2f98de0871b0e3440c46fb85561bd2207c2ab081d1be66c28cc88def2b740ee8b7c8deb0b8c207c6bb0e7230a465e840f081a3ad236cc3ed0d860b8a368c5fd0b0634ea367c2531d351ae62168505182a2ff2352c4310ec51a0e2188cf91c8d17d617a8b4c8b6b002c5b042319a4e08c2230c215053906060c08a5484ab09547a84107820e3dea157c849055d113e12980d105422ab2200c0bf167623ea1ecc649127d0d860e0836084ab1a9435e4145929a095444b41078d06193c32481070cb605141d388fc820f113c149865b0cae35dc08581070272118421e814508a61f9c2fa83591ac20de41ec84010b1e16d21ecc907121223a441b83d91201113e32d86571aee041c21e8145089d17d648489070fce25ac2fa8c6f0c521c8c64b86b910b636c44b146b991d2047c41b446f8a6e11ba341c1450cae18be32d89048beb14e447f444f889e140a2dac3b30f5a14542fa8c548a070e6c47f42af855e) (ReplayFast.packedGroup 6 0x1c9c68587550c2617647d18774857b17a47a342b38436047c1d7865b0ed5047e08f82bd1085047e18282c9120a0acc08f89370632193c49e4319823e24dc1ec87f3120a188c2ec8319058a1d9c47a4319927e184c47142d381f210f4083811885671fcc169893f063224f415582b31e3a004c17282570422223218cc11f126e193c182c11f1ef624da169c095023e24dc08387710c460b4c329844118f233dc658854686073b3c00942d385a624f41598305060623d2182c0950566047c49b8771050e180c12782de860717bc7678f1d00250b4e08f89370546354c47a42b3823e24dc08382b3053e0b2448282d3127e0c0c09c8843054e0a8c47188f51e2207e4778430385660b2448282d3127e0a7c08f84fb126d0b4e08f893705520aac4718d0b10850b2608f865b126d0ace08f8937087a0acc08386bb1852045442187f31bc6354208ac43d020e04e408a42b3823e24dc31787f3012a047c49b80bf0d7e340435d8cbd18521dc4159824f04a6238c15e8843019a3a546a88f5f11ea1044164893f1ee6189c29a83d101ca024408f893700ce024c4898c0f12510af608f86e5126d0ace05f811f126e0acc47a82bd1aa624fa15ec8f5023e24dc16988431f4a0af2169c6bf1a021aec65e8c291aa2366c52442bd8c461aec65e811f126e238c39c8dbd10863e8c49e42b3823e24dc35d8c2919aa1b94421429b88ae178c22483b3063a16547178617189a0a6c18c411f856624fc1828843023e24143f982d311ea178430982bd11c50b4e08f8905056624fc182884301e61fcc1fe82cb05a6238c154858b01a2184c2d18253050610342eb845f04f633d436e42d3856624fc1828843057b312c15e42b38566210c079801b05790ace08f89050fe61dc418180cd11ea328c1518c291f8e1b7449e8bfd1a2a24c416983cd080a0aca08fc11f10860e2c688893c8717047c42187850fe60ff478a838b0dc1047e3f9811f060623d44718db90d0a0e2e6808a3707a9047e3f9830311ea0ff4182893f198624f478a86dd1852047c6828928860b0c0c47a85e101e21dc41828905193a37bc33e842f085a117448f89310fe603343fc83ab12250c1618188f50ffa0c1418188f5128e213a182c30311ea3a1c49e430386060c1416d8f6d089624c2182c303051e24f4218830507161fca182c2b706072414243893d060a0c0c49f4305881e0aac78e80130f060c12181c5a70605121e08e845b08df04f4735444b920a1fcc15b828f085a0e2e1c583d5842e22321c5c0650efa02fc088878b060b0e9448f43039ef20af61cc8928856702546e185a70c7e178c66b8db705ba33645b48760853b07645bb41f18526004a0cec0950c3210dc21d84091f31066e109801305ea0bcc0ee414f901a0bf468141338bb2152a097c33715010496768801281d70a6c0094095860a08143084081851635c201dc1f1029e004e04a8013007622f43ea808105b60a7468a812f04a60b4c4544081824a004c3ea83fd007622f42d3809511561d343a58283115a0a6432588bb1bba1a0c2c1808104b62aac15e85cd01d6066c280408180260a6445d88ab007622f409288a9033a20ac67782c3026602ec040412f8c7e11240098283024a115c2f185a71a2a370c14f8cc7116a0ecc2ca83cd171a10140cc8cd9018e04242e5860b06e636d426d8dd4812b00ec45e81250b4e0252077c25d01dd004e00987d4812b0e647bc88b2802700ec45e8013056e004c04a80f9180e049422d813d022e111c09288b11e0e0e8c45c4013812a004c45682b31bba192c3e04013807622f4455812f012a0c0c009838b0dce1b143c487c88717025409283fd17fa3c541d783a5116a22ec1cc85e3071620c446988d101e609221c5cc0d0e5a150a18ec5e30c7e31d2181c095024a0ff4066844b1f8e328c3e488bb18521b7412e83028027004c243872e86072ff45fc8568825f04bc15188aa825f04bc41582b3024a02541fe831d181a22ec78a82870dce1b1418182e6863b1e1c45c412f812a00ec464882d025e0c0e12782571be21dca097c0950076232409786e70d8a0b9c3bf86c8825f1d443a7803b119204941fe8bfd1e2a0ebc45a87cd1175025604a88ad115204bc181831d054e0a84416431d812a0acc454812f060622b4092831d105a1cb43978d23117611246ae83af10610c7612980d1024a0ff422582e486070acc166812508b60254097813d115a22a41fe8d1511763c543708d011646039a097c2b3025e3ef445480d1024a0ff404a88ad04a622ec78a86e11a0203a403086e70d8a04bc15982d704c6169c39a8b5107e20c0c7e6880086070c74092412f8566025445688a91afe049445d8d23115502561598095060604bc4154095807622f404a88a907aa22d404a8125071622aa1eac12517fa1b746148db9007623240928d050fbd0e2e0ce88bb0b2a1912181c2db1bb90ace01d88bc812b1acc01dc7d50606049415980cd07fa0e2c04a803b116a22a44a388bb08623c546f786e11156340471580bf042e37b4072438b860600ec45a8125115a103c15587d505663a8c1f687230c4e18a43a5874d1152167429a87c904ba0e2c2c1859717f2163c45d89af195603b414186c9058a17cc2d7816d196613642bb438b915a0c0c092840f05561f543e482b3115231dc18ec3ab115d025604a882b063a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c362828305ce093c36f8ca50b5609b415b809707ae0eac3f443d78d8a0a0c6c883ab11050ade44782570fe9025e21682830bb2025c35c811e84db036c1eb425b84b620dc08388410ca6211414187bf19421b9c362826d1b220844411426d84b6041c09e8653108a20dc42087bf19421b9c36286df194a0ff421882b705061b346c88f511e42208c127829f0cb2211c763871d04da002a32ccf0705a9096e15b81071082194c12d85ab0f7e0ff41478835042621147aa811f0cb20eac41c46b38436047a329c2990ca51a161fb867f885a3c82329c7bf056e194c7ce88468ca720dc14186530dce1b1414a8ec305c5194e083884107fa0adc0118bfd08be20fc217883b0ffe16ac41c84d90752047a15bc10710820a0c41987bf07fa0adc41b82530ca6211414a81750cfe331c05f83cd107d194e4198283020e21043df82b7106e19061298d3f19410ade083884105320adc42284310f7e0ff432942b78c820a64422810710821efc1fe82b7106a0b047aa811e8ca70a3c3a046459aaa1b32320c833020e2104109883701d607c442288350c77348c3df44cb8bd20a5425a448d891a12dc0c384ca81ff03fc1658e3c8c5f13141824629820e1cec481461f81e6395a1b0c5a50b520f5418c861e8397072c62f42f783960bda009c3610025186671f80128427084c00946178396386a290c521002511f60e5847c8483072c120450b8396142a308c1cb10bd182e0e5889a8a031404009460383961e7a2fdc781002517d672180128bdf072c64245e78396337a0b1c1cb02c5178e0e58ef48bbf072c64c45cf839632da2e3c1cb1e7517060e586e88b67072c3e845b18396321a2d7c1cb1b6915ee0e5857a8ad7072c2b545a19db6004a2cfc1cb1f05167678b80128b373dd4009459383963ba22c8c1cb1c5916060e58efa88ff11fc0094577839639722bac1cb185914ce0e5853286330c6400945158a2a004a0f5c1eb002515a60e58c4683cb079400941e183c2004a0f1c1e30025070e0e1801283830704009415b8396056a10ac2150025147e28f80128a5f072c2974531839614c20e4c1cb0391149629280128a47148c009452b839614aa293c527002514e629c80128a97085c0ab4547887e30da2a1cf0f00250ae614282b886d73d74009415784261bbc14c821300261ba472e836b02ae0bf42cd436b842639741b540ef87f61fa204ac09501dd150604a85908a7302543d44169812a05a2296c0951dbd148604a858085d70254175448b812a122a28ec0950b61082604a820883ff02540ff4513812a1902280c0950eed13f604a859289f7025427e44f7812a33fa1a7c095069d13d604a8dc6827f025409f41e9812a07a2270c0951a8d135604a84d489b3025454644d3812a2a92253c09519a1122604a8d82890f02547ea4485812a1c02241c0950f75117604a8ef6889702546ae443f812a3b52211c0950e0d0f6604a84d882030254080411b812a046a1eac0950bcd0f3e04a84f68797025468c43c5812a33b21cec09518790e2e04a8c1a86a702541a940fd812a03f218ec0950a410c6604a8512860b02542444027812a009a0e8c39d1eb2074437b42fb85f62de217bc4791e4d0bce50a817d142d06fe0df801285e307e401d4103812a111c08142e9866a13820f7c09507ea08240948c1683cf0a0c763884d11f106261098189042e39720c4c1e70426226c7ad82f5031213cc66f85cc83cf084c14b843f03ce0f3c241852b183a13cc0c441e7852e10fc17a8213002607bc0f384051e62121429584f30f8d079e0f781e703130bd4179821300262ad459c81cf0be905660c4815903061e62170cb7b03b22b6a034c06917262b240ef8b9c80d30b840348bea85c3076c1704085810a395a170c1d916010b263dc879284bf025417b829905e20ba40118213093218ec27a85eb078a097c2ba4297852e084c14c811f1bbe132211ac4051d5e0f2c1a08234857b261c4b9850512e90a6e159829b07220e644e042b387360e9c1d789ba8537272c1d289bc8503008c1da80bd013d03c604a8b8d0b2a101401183f301b634ec05d81990b96098416e84d30f1e368a011c2b30ebe1c9c18282810eb60af43bc82a500460a6c398840f01e226bc3ba82e5049e37bc216876510ae16743268d6685370a043ad829b057b0a043ad830500460af418c873105921d5439382a11a46094c3ba82e10a3a0a14009431985021d6c01183190be21dd218ccd4306090af6140875b06321cc415182bc86330a043ad830500460b243aa87271a4634f43ba42bd80461b0c1f68726850303e414083190ef10a061408013042a0c12140c023057a1dd414087310556103c78e429385060ef2140c2bd0eea008c0a5814d05021de439385d907fa3c5436e86e7197a1b1465c87550e2a0b1c1498fc10026093c7a8431982960534211430580460b561d7811e85371de416a829b0ea90b5639385e10c250a6e06d85ab05a23ce2084c4490c7e0f3418e810905350af614a82bc8047008c3b542c98b6605240a682d501b60932011c2c9061e0b2432482c9020e0c6418287270eea008c39887670eb50c662f78f468047008c00881150272129a164c2b305921d7a182c2b30ebd0b263b5877905921cc408383050e4e36243ba87670eb60b1472943058eaa0b243988b5d0e4d084610880128593) (q (ReplayFast.packedGroup 6 0x62417a8297088e1e2c06b40df85060bba06bc213033616d459e857506fd025612d8095075e047c00580c3875623ec1cc8712804b002c47486b3001623a4109829911ee0094218850503ce1c6466d8e450fc90256011825b048e006a012c00b11d20b04682897880170094005825b050602542f886e30fe9025601280c311ee0254005825b05060b8c20789410b4e3de41cc892a81870254005825b050610c41de86d905c63c8435e868107f6329420885ff0b061f943fb826d0fd20ddc67185a71ef20e3204ac00b04b60a8c0128283012a05d447b80c304ba037a061c00b04b6025479e8175053e030c2ac8e050bd6009415188f70b560a0c06b816d01bf21fc3f28ca1198a3642061c00b012a05d412d8f3d16be047c151839711dd0256005825b05560a9c04a88e70b4e35547bc895c812b002c12d82ab012a1fdc012894103e20b6c1418ca10dbe1b9c65286c51b2222447bf825d0186086408f40c3820e0a0c2ae85050cba1b4204ac5ab004a35546e98f79023e154c04a8397125502562d581f100460a0c2188505072e1fb472286df0dce329436285fd1b22160c04a8886804b0a54005825b004a0a7c68a8f3c804b0094005825b05060b8c3618cdb07da2ff43f74025804a0a54005825b0506042479e82e30d86103c1f687f6804b0b6c01280bd8046136426a85ab0097086413040258892009467e800b04b60a542fb820b004a3df4141804b0016096c0128f7d0a7a37bc04bc3a51245012e37a88f8804b09bc00585f7052a082c14186848017047400d84050016169c22183b308b20b6c011807905ae00946bf811b0216339c2cb858f094e144c348863d0b7a16fc36684250bda0f140b48f8d017a025c5a883f1098a05c4025847f03dd012e646804a812f008c08d810b017a116404c812905022054025c04b1341002e08e801b01861fdc00587e5054a0a4c04b40c3880a025c65086df194a030c1dd800b0506162c7ab858301be1d5c3a9849511ad030e04b83fd001603cc14188f90d06348c2c188e704e630da04bc11d0506025c3fb894100360ff40758595079a02fc1d58711122e075c4738c770b65025e04b87f5023a006c1d583a50fd21ffc3f54097823a006c00582830b160ff404b842f08be1b9c36280f1045223dc1eb80c30eb20ada114c023079a042c06280c7049103c606d83d711ae1e3407540978506162c00580f308b20b6c01182bb088608a41f180db01b20f5c46e8487012e0d7407886070e790aee08e801a84531014141858b01e608a449088dd079a09ce0858daa8453025c011822902160314124c09f025908a61e682288017047414a83a500162504490801b07ae036c16383b50453322c06ac3ab1229002e1d280f3023a03543fb89230036101400585d70492089e1cc892c81ab04742ec801b080a002c3f5809703e203cc01182cb0cb203541a7810b0451002e21881f100460a0c1fe8ca10d4a1b7c2c18ca5186e180408580c5018e002c13985408417096c15582a302ea23e46cb88f6821f008c12387e707fa0a0c21885d91e2a1b7436f86a5197a32942c18ec7021e236466480fb11d20a7c0f8811b0a12042c67488fc821f160c06fc44301e636ac085840519cd025e063804a8037096c04b801b021e037c15d890916be0b5206fc10f0036037c48482d7003609b4474820b08160eac47d420b9a2a241c14186830b06199416a413786aa0df206fc26d021e008c1098299026e082c47c82c30c96169c1ab80df1c6a33c42da822716d20f12105c2bf026e084c14c828301be2fec00580bb1ea618543258940821f006c08788f112020a6415d8e3b0906237a087c01b04da043c10582bb1896194e1cc88fe821f10b400d8283090623a41098299026e2ff447b86df194a043c763448384da1be2105c28311b2235c1098299026e23947a9810f81be002a00dc26d0506043c105801b0b16235c46f82a50cfd006e105810f01e6120c32988e700f2006c4ae46538506094c66382a111f201e416a44838416043c46f88f1126a348c6bf89328417043c3f187e50fde10b413683af0df2047c03c87f6821f043c2d580db04da03cc01182830ca61fbc2168bfd05a21b9c09a86c51e420b9c1d582a5049e1fa43fb824b08161dfc10587f50906176c35c4653821e09b40798653085a036c1418f211d360a7c1528257026a0eac06d85ab049e092c01182830eb2082c44888831b4a1dfc20584830bae0adc35cc7630e2d194e625826f87322492136c3f707fa1fba087cc4b073223ba04bc25b012e07c4087826f051e194c13689088ca70a5414789070bb223643f383f705062ff435c86e1023e340432a8219110109be14a826d04de0f5c329865981021f8a329c26d04de0a541eb85d90506162c74d86b911c6095c320c21910f90f5e14187f50b162392137c2830fee1b3c473426d859e169c6d0864705a9043e14188df051e0a5448089330c821fba04bc25b05060b1c04b828f052a07c448089330fde328437386c51ea23644127826d1111025e0f8825b17fe025c14a828f021e241c1378659121109be5fe86df194a10b41418ec7073213fc28488ff1ac223f204bc25b0b562ff437386c505060b9c1278d5904de036c163824b1a4e0a5404b83d7041636921ebc5ab0d8a0a0c173824f01b60b1c12587f71b2205b4448409797fa) (ReplayFast.packedGroup 6 0x3604206845f019e03a4786893881d3178447940cf82e2095c17286bb197a1afc35180611a02038c05f86bd00ee0f4c1ed80d1019e189c20685dd0c563604369817b1c7214dc08a80e9077e044c2c487090d2e05ac2b1819082271274247819281d313a42b183010326064424f814102d501de030825701c602fc0bd80e915420f443138d810bc201dc0898171905e047a089c3fd07f2044c0b88c8d079a260c3da887701f20b2c5628eed03fd05c64bf8f0d13a5044e4da83cd136101de1e8862b1b020ff41fc8e39022a05c403b853505b6373c1e48417084e04f40894171938e0f344e641158a6a10f408a8d8900ee21cc43786871dda307a0b6c0cd05560b9469086bb0d7e104465e8d011fae189a0b4c64f033904de3288b8c81e30684078412d830a06da075c0eb06d5004e04e801282430b1479b835304f617cc1158304823705342be8304821f0a2c090410b8a461482084c2eb0a3903c6120821281bf13841ea861c81af0334155825705ca348435d86bf082232f4680862707a21662057c35306c60c1204ac573007501fe275807f0379024e1458d9080cf036c05d4033878a18f2012c3a7023d002e221800a803731342558530801710141e78c368013002c08387f1004a047c00581070012210400d8903006623841538629019a0a0c64988f3052a07c40908938804b002c08380091082006c48180330c520a0c03382950049019e00581070012210400d89030066238415386291272019c49d85d901ad019e00d8645020e002c00d80330c52240c0048841050607c401240338016041c00488410036240c14186e311e60a540f88939006624ec15585d9168a0b8c29a86bb0d7a30a46528f5f1c4e024448e85190126249a019c10700160024420801b12060a0c37188f31e0e047c78885590129009664988f28013041c00580251fb200241cd811e801301e400581070036240c00488e10c5224ec154803311e6178406b40338016041c00d8903052a07c404089388013002c083800916be24ea004c00b020e00241ca89108013102c06d800b020e1d644458067001216ac26d85cb0b06006c48187f104ae009414182e70d7a32946d6810b072224746458733125e24e42198c8e8013002c083801b12061fc40328257004a02443b687690506193432385bf05ce24e449d86bb0d7a1afc36085d90d1a32f46528d010cf20a7c15280e3072a02bc1da88f30066244461c81f1125e022c1fc8433018216642ff83db019e161c2c280090c49019e00581070036240c3f88759111616ac06d80250506019c3268647127224ec2ec868d053e02f60fe824a80cf002c083801b12061fc43ac888b00ca095c2d58cc10d59009600581070036240c3f880250c52095c29d40258016041c0128d6b11c10096083800b0036240c03388f3054202f407589390bb6035c03c802481af002c083801b12060a0c656893a817b006c03386cd004a34f4141800b020e006c48187f100ce23cc15082df0d7632f422789110d9a009449d85a30bc238cc31689270a6a1ca41c8891c80cf009400581070036240c14182951a4e24e44708d711276153c3b740258016041c00d89030fe20a0c08f8025021635ac470862901a2019c03080bd11e60a540f889390a0a3d4435e86bf194a34042fe8d1301d2160c48883f9187224ba05ec00b020e006c48187f101a20a0c05e40678016041c00d89030fe2047c6b588e101a218a4141806701ae23cc05ec2a105be1af435f8ca51a0202f206bc00b020e006c48187f1023e35ac47080d10c520a0c14a81f1127214146b88f5112761afc36082cf0ede34043828d8d0a6a344c1f185671222131c06b40678016041c3f880651116019c488811f0816137c06bc00b020e0e6c6548926804b041c005801b1206047c3f882831e5e04b414f80cb07e2036c470862905be1aec35e86bf197a329468080251a2623cc48880bd00c201947e6888a817b041c005801b12061fc4689891101c603a405f83f9125e0f3464589391302247204ac39b124d0096083800b0036240c14a82cf12723b0449d401b820e002c10d8299012a24e2005c0bd0016035c48480df120e009412d810f0035009605e800b01be241c21880251c8a1f9a012c025001602f407c81f101be241c21880d712120a0c36e86df1a2e329446c8ec7191e1424282858311fa047c0e384471ece22043f380651ada1df206fc2950049035e0128d55023e002c05e85a7004a3de41cb88fe817b0a3c012409584260a64141811f0a0a0bbc0c484c8804b002c012809501ae037c07889010016242405e8e87120d02f6158800b004602f43f3811f07fa03346f783c3085e0ea447e87f911f503c6216800b01ae037c48480951bde009206fc0d7012a009400580df0c8e18fc08f890701e224041d188fd088e1f9c005828307ee0e8c47e83b1086239147a986dd09fe04dc20940f18862002c14184050fce0ff40668e4507461a0c37088fd0b0634046718401186d037e06b8095023a041c09e80d70016037c694865281bf037c08f85a701ae0254012800b00460a0c48384310fce0ff47e38e4507463d4c14f86df11fa13fc24c81e90da6111c1a18ec503320c2405f83c11201037e2d380d7199a118206bc21b052e0a6414180df01ae0bbc0c440d78c96111c0cd825f01ad037e14c809501be))) (q (ReplayFast.packedGroup 6 0xb347784207827a0e7a0f8cb0501522ad20f7c0ab0152288c0ed8a1483cf16ac20485d283af002410a809516f1071e50d81d314ad06de5ec81df15c5024e0498894833f2e645b68187149506760c2818f147d04d609a823100cd066e0048ae083331a8436d86990d960cec55985070919064e37886cb011a2aca0c4c1070311064614388ea831310ec23541758c921024185841908c505c60048b5882d7030c17f415b8d6e0a3209fc009033d04de2bb81ea8247084434d41198012046206ac009022d007609b860d02261444109801d0392048a049c09303a6035200ec113026e182407b835d0042007439e81370c1a277c10940fb827e2dd40ec80fa826f084c0618b790186008c10983310bc604dc00e41138426044c27980c30b62086c29782970d62142c17c85cc82830ad425a41138012044a09fc41b03a603ea091cb790425044e06182130436085c0894115822a073c0e98b28822b2cac0ec8b26822714bc0ab8b7881ff030c00140fb88362b540e68abe81df208417081d3039a2b1a049c09315c1034e2b2856301a502de1dc80b718a9030e10b82fd05ea084c07780c301de086c17e82f5042603ec1cf84730a1614bc2238e571ca203dc2f140fb81de086c17e82f5042603ec279850b0a5503ee17e82f5073e084a077c0ef042e0bf417a82130b8e0442077c2fd04260bd416440e98b3e10aa073c1111cae00fc1c540cb8c6a032a061c0c30221037e3028602818712b4022815a810310d404081d3018503565b88ad103b22ef2069caff17d207645cd40cb95262a3c0e68a9481870734561409783aa2c02049cad1039a2aea043c04b0441020614e8ad680f31ef4121404b843601e407c804b010e23f439f8903088e00240408837038e045a040c04b010e23f439f80c3120501e6025808711fa1cfc4818079018620da03cc04b11d2021c47e873f12060204483843100f237bc3238908810f012c03c83a50cae240a040c64d00f3012c03c89030e7e10f447e86c7074223ea03cc04b0ca6012c1d583a511f61cdc47e404b85b601e422d804b0012008c04380810126025c3338215126a2ff437386c50bca11bc47c409780f2024c20782ab0102021c10a85e50df60b9410c80970fa6095c3f2409780f2116c16d846e8127021c03c8093074a20ea049c0810012146c3108d2e810308540438081108a01e43df8ca10dce1b1404982191045020603c804b0102025c025807901de012c03c8737044d020604085ab00f2008c1cc80cb1256115406983a507562ff4490891508ba24ca069c0790732032c49586dd024602446c38e331f15032e03c840f0556050205ec92b050e23ba043c087049e02042d580db01e60b4405e8d68810f02046258079010203cc6b485ab08b2008c04383ab074a243448c845d0e6624944958e9b05160852043c39900f1020610a808700f2020406587e311be2ff437386c501be2392043c04b00f202040658e3b04da034c043894081a7020403c80cb1c76012c136845f0dc2340436e8cbd1d821fdc32a82191121032e04080790196035405f845b0886034a06ac079009603544a087f50c260ff4073840d1c2d035603c804b01aa1fdc1548ec10e4a1b141cc83a51e3a1fb42ce87ea81ab0ff432f8ca08197035405f80ca81ab110c03c845b01a70b6c004836c8197020447280790fc632843708d010eae0eec3a9804b11ce125446b83fd01aa323406280cb01ca01843d380d30429032e01180ca81ab03bc06a83ab11b5032e065813f1c6d035607480d481df0eac48b40e98552168c07d8fa701dd021e22f86e70d8a021a06fc0930c81034e1d2828b124635c446e4087855203ec40c87f481030024011864d010211c4239851709f9020610a864d001211240118081045e0b7406f84cf0b52199c02582db010e2f9c10c85c104c22e4c4e88bd70316220c3e5889107fe21f2043c04b00f235ec14288d711e21f94412821910fd02063268009089203e467d858d136e09fc0fa8e3c80f3012c0048023105e24ec03c8841042a021c47080d301020ae449c88f30892193407c85e91d423bbc67d891d0a2e16341c880df136e249c1d08549040e307c4884087905e002403c8841042a1fc406682b911e60b6c09e804b12760aac1628b55051639ac49c4079842a086441787f1009624ec16d80091116095c03280871272176404982550d7e2474680844700f2038a043c82f0fe2222c0328257009624ec00480230cce24bc1fc80e9010e238406885a305521d1c32a82850cfa1abc47940878c9a1164025882f127600241688c4b010e23cc152828517bd021e750856d010e132a074c64d089220bc16d800900460f741f383e5076e1084506861d0c360a1428b850f09c223cc2a284fb165e03fc11b84c480f302fc1b6404b81d20024011804b022620bc49c404b809620bc0748b5f0e75012e5af864701d20b6c01180790a9e326c24281150812012c6e241158fe2210476c88f282130a2c14288f681d301e46a180e9022a2d7c1cc8d5502ea04244778fc70fd90426011810882833c7410a41159a8603a46aa8b5f106a18ec41941138892112a074c0e9108904263d984250c8e153423b8383045a0422074cd5516be23dc472821501a60ae2067cd4105c901de030825705ca1aec35f86c3197a340466d80e3017e01dc1e983db0c4e) (q (ReplayFast.packedGroup 6 0x14bc145813a821f08a40878191075e1d0c48841919072043c0c881751221064608785a7073224340c881c11ef223aa0e0c1c10be224520c8c399121a34a4087c9170322043c0a08c95122106460e8810f0d1206420e8c003122a244402586230cba064408781c102e20a2c11485a10746242a0c8c10f1aee24540e081910006012c311865d021e05c20b4c287031d043e3f4822903ba084c0e081d1055608a40878fdb05ca14d435d8c291ebe024428c81691215043e06681c10436095c08782111105084e00181d1023a04f20e8c1d10425086e6c489148427050448841dd873624320e8c139107104ce6d882b10265070600188fa827714240164137800603cc6b48260822703cc0ff40998132070460b40f180062362061c00304c1025e2138118803b08f411c827a8007030c00e82f9012e084c0ee865b000603e41758112803b03c409b80970426074409d801c842f11cc23d4137812e03c408981370426061c39f8226826f064c08940f18436000c04b821301860ad407c82ff01e204dc12f40f18436084c04b800301860ad407c821703f207dc17f82ef0bd20bf40788113063a1edc3cd896d023e0e6c1d689ac842f0bfc13e85e903a204de21b852a81e3000c14882ed082e11143cd8387184900760fa801c812f025c10b8136812f030c1098b25031e14fc59e809701e10026004824084f3002413c430780120c1a02cc00900b10c36004830c8197002406540ef801203ba0b0c00902c10456004811481270024049422180120882103c009040d0d860048c4884170024105408180120202073c00901cd01e60048078824300240904357801218ca04ac00901290d560048ce4869f00242fd434380120d8219dc0091d9907b600481ec85e3002417843398012379a198c0090f5d0ab600482ac8617002477843058012186217fc0090be503ee00480fa80af002402b40018012000217ec00908f90bee004836885eb002424542ef801218e2176c00909f906a600481a885d7002472b42e780123cda170c0091b5d0b7e004839c85bb002456542db80122d9a16cc00913d50b5600489dc85a3002457342cf80122c52164c00914e50b1e0048bc08587002453c42c180122bb215fc00916350aee0048b7e8573002459442b780122dca157c00915790aa60048b88853b0024521429980122a7214bc00913ed0a560048a348527002452f427d801209f2147c00914e10a360048a748513002453d428580122e42141c009143909fe0048b0a84f700245d042778012293a139c009162d09be0048b0684b30024589425180122a52124c00904ed05ae0048b9e82af002456940ff80122962075c009145d02160048b1080770024530402180122f4a00ec00902d5000e00481410426030c00e80030a9601a200ec0090282084c00e806901fd0076004801d01863afc00482130226144401081c901d50076061821304be00740a0821302260214075803b00d323cc14489388077002407f401d8096002417682f90282084c03480fb007603fc00e860b1dfa114455c406985f2030c109806902ae089e27982490bce17320abc0c3044d01a600482f9003a01a2042c009010a178a034c0090186084c10b815700d1089e00480690425077e12b82510ff5074e1ae8f02836f002415782d901f5066600486330156032a0c9cd89029f08a40a0839b124e26ac3c84141875e08a2075c00901d6053c0a084290bd200240c98e568283050400480c31a59050600480eb028203e417d801c8283002472b814103270be400e4141801205020c7c0090005061e0048b78811303dc0444183900e1f6a096c0090c3d03c610980f103e6074a078c00901e2084c0db812d0e06077c0c78a8a825b084c0c981df15f22bf45128acd009a066455a812d05da2bda016c009005a2fa40c1800904dd030606082588307081458c402d801200b453b80ad15d50106070802a805b00b40c18282805b0024020828315d609ec0568a7703c20a34028802d04022f145ea8bdd09d601f40dc81fd0d522eac3318e808307068c13f4041801209cc004804114ee061c0fe8bab0306089a0c3c009008229dc5f28187050909fe13f808680830a0c0bd80411dd90a3600484b9050b07f45d5428384f60a060fb806d801200ea015ce750d3e19b4275804d00da0e541d6802a84ff00240618bea84f70024139cb1904df02a4575422797aa1714113411b8946046a12acc431b760954631426d80460c120cec3e70339097e004806883a72f340ef8adc812f074c04b418b8316291c12f86691481097e0c6838e84b729a453283711435064e5458bf317ea2c040c98bb4831f063c5fa4007808a001a0b4c3a7045104466388f8105c9041e327810704ba0444705816884ab0f846e841e784520ebc1d685031dae240a069c00901a5045e004867a822309740f340598222016408b42498952091e279852a848723a41448906825f04bc53f833d17e104be19c812e81d315d407442418e8a15d211bc29f1dd508c61088260832712440c9419d87ca0edc317418b948e062c0ce401b98aa006a117c1ad010d08b61e5863c845700dc24b83710a1908a6025811e844f00245f54193867612dc0c984cc844317d4293834282d310ec20481070f4205a42c6853881f703ec20d421995ea2bc42af8af2842b14b477180268417) (ReplayFast.packedGroup 6 0x20d4372811881db04643f280ed0481025e20b809683db0d640f6422188661b520a0c109000104660a088f28223044417283d10e3503b6153825305ca1aec6148f5f1e4603b408c80ab019d046621e8118842f0e541c4420781d60e5408740d184a603440328c7083df043c754816e81330d7404c41ed872a0e120ecc1ef000101060268040838f071c00040bd817a0c72085c04d021504ee1b3813a83a7111c0e941cf809a0af20e5c04d0c2101a602680688197013406541c9809a091a0dec04d044106de026856a8367013418c4109809a04220d0c04d0a5d067e02682f68333013430b4197809a182a0c6c335064d062619a8322821f0d4408741818692043a0b7c34b021d05ae18d810e82cf0c4c0874165862e043a0b1c341021d055e19f810e80e301c40874143862a043a097c4d1021d04561a3810e820f135c0874105868a043a07fc32f021d03ee196810e81d7102c0874021809a177a001c125059a0a2c0758003004103ae145800081bf00040f1800103d60a74141803501fe13ac03e818f000206e4354868f000205542ea849d051a16f414440dd833e202c0c6818081ab137c08740cb8046041a058caf715062c82053c0a7143e02a451840a7815602b454b409387e60f8c2e8860d0ba5018e1f983f100c5022e04581a10d35023606e82de8117022c0248da30d35022e0a384b31b76012456f8c43080601342ca83430ba1021619b833d14b501fe09e80d4809b012c026801b021d018e0fc8e98809b064c026404f9482076450d404d80960eac042804d009e018a026c04f009a012c2c0807f0402028c26580fb040e06241c74085809e0134025806300fe08146e780ef06be158c2d8808080ff0cac60f85af08163c2a031c04d00d9013e0fb81f9183d01361958455010e01340d181a504aa0f8c654404d810e068c0d2834c808314bc12f4031825e0742000c093009e013403f8001014e09ba000c0310082022c0268093009e000403f872b00c6029c0f981f503f2127c13f808504b20afc74f81648063022c0268093009e00040438063014e02340d7819704fe00c41394041811601fc0f982ad00820582045c093009e013403f80a701950136049804f000201fc39581f703fa081410080ef01f6021c0bd804d039e055c1638e75093e3a7a026c17b01162d8c39582a9056e0b6c18084eb009a12e473a86990d4e19840de80b104c609ac15d80df0dae15e411940df893630d41424093812609440fe804f00fe0abc16e817f009a024c128800105a2127c3958205058212e40b340c181be16ba049c0ab009d01fe000853f0485018e05381f7059d013e141806301fe01f41ab830d00020b24043808d02f606940ca81a1051a09dc01d84b7009e03ac102820105860a3c275823d187e1a6435386cb037a098c04981ec809f018c1ab8087034a0a340ca8277096e00041648491034200ec0bd8283011a03fc03e8143061a0c0401b8c2b009e1a6434e86cb0cc21ad4188807f0586080c147823d0b26030414a407f8d961a9c0a1800105920c04275807f0dae098c11282930127164c299829518ae0a22031c00105920a0c01b81f701d6018c0fc81f3058609dc043817b034a154414e4063848600060008063167a01b2031c1f7005700ac14180a901d500ae05580ad04a1006e1d6811e8003024c00083b3009612ac08a852f137214ac1ba8313063e13bc17d816308ae006c0828569021e0d5c031802a82c7012c08a852f05f612ac29584ef00020c7c1ba82f7010e0ecc1cc84530e1a006c1c5810502de33a459e85bd0b7e06ca08ac04b0752021c0498001076612ac1148b3d03260a5c2bd85911d0a03bc2788c4d0ada03cc613830f036e0e340cc8201048a06bc070c5630101024e000804b09562edc189810f00530eb41144001809612ac0008c41064e0c840068029008e0dd41b9802b09e60722020c5c5031d00ae087819306ae0cf430b8163039602047df821701de19ac049817b0082055c01580e1022a0a620abc16b039e0b72015c02b015a055a020c2b9056e010416d429785aa0a5c0e782d881bf064c0e540018956012c1d88375031e037c0008193048d037e210841d0852037a000c04b0762063c1da800103260dfa1dac31701ee03d40c982f718d63f340434001967a000462a43b1809612ac2bd852f1d0a13c46e783ab9b120a6a1d4c60f031d0e8e34a822687430e9c1cd889e84f30954121c34d04f2043a084c109048507261238f0d03910e7e16b81f703f237ca037c06f021d046605f8118873b07ac1bd4399844e063a1cbc5bf16950e56195810e83bb14140ee4391880e043a117c6c7021d000e001822e836f000c0db41e78006079a121c0030485081e0018206828b000c0a2438f80061f0a1c6c0030b9d0e1e001896a86ff000c74940878006021a09ec00302790df6001899486ef000c44b4371800626321b6c00311f90dae001885886d3000c4a643638006265a18ec00311fd0bfe001899a85fb000c40242f980062262177c00312c50bb6001885a856b000c4a742b180062662155c00312c90a46001899284f7000c44042618006200a120c00311d108e600189428463000c4b042278006197210dc00312d1084e2058fb083d3000c11841dd851600b20e8c34d021d062622081890c8612a40f441c186b206466e7810e8277)))) (q (q (ReplayFast.packedGroup 6 0x286c1b7800514ae078452080110d2619d450d8035011e01ec0fb8a2c8023001452b81e11482286c01a8044800b00bc0da806d005e0044532825b00090046008802f14d2286c2588049007a3b9410f80d502f6065408f8a67149a12dc2af80b314d608145164011805e29a401d81d506ce0014532804904a100160178a690076075450d807d002200dc0028c330dda19c41dd83811ee200740dd402f805e07ac02e81c6805f12a40178a5703c6012c0e4402f9482286c01c8a670ae200bc2768a6b023e01f401d81cd1cf61aac33a83a7043900be2b8803b1482073450d807d036a12a4008802f0a5229ac1b381aa8073290401d81cd143600d425480110926055401d8a41039a286c03e81b50d161a4c1c08675043a0d9c53780950a52138c0dc4011802201342fb8a690072078450d8a5700fa139c1158a650326022a01cc03900d901061018a62807329a45378a41009a286c01a80410aba15bc535836f09ca00e2020c04114ce047c2af81f914d5017602581e4808b01042ea8a66808316f4537402f8076290452b81cd0976010408d8a6d040a28b41018a6304ce3854354868f005e00d450d404194ae00ec52e82690196080c124401d84d22972008c60d14dd00265168a5718fa29aa000c0090146002400081f91c99000600080cb0dca0042000c00101b603cc170401184c60034004800101b6008c05d809b0912011401f809500da0504108802301b60fcc1f483e308b2030c05187a5044e1834049810b00ba12ec107400d8002036c07982e101760034065400980960022006c0110351002600486e50535002600080db016a0fa4079845900120534372812d02520034244804500ce064c09a82e104ea11d400e804b073e089a00ec1bf0096072412f400d83a605440444009801a00041f1846701b6045c0968129031e0044223804b03e600742448047008a00fc0588009042209040f480cb02b221f4150827a801300241bc401d823e02640e283af00d100460c38108801b03cc02081310272000406c80db016a0fcc1f883e907c60034108804b0132018c03a8011008a00fc0c986eb0096089c12080cb07460e7c2aa806d0a0216b42de801c80eb008c1044063808e11641048177028e052c0c9820f00da089c3188c54801b021c0268139088e0fa422c804b044e0ce403a800d003e074c04484f90bd60f6403183c50e1e3e5203ac3e901e611640748075091200fc0a04075828e067c0364041800204a4096400180822d440008051007e01d406a8eec808301040008b51007e068c776408587360ebc4ad405787360ebc40b404180022d4401f8eed0096047c018c1f7040a0844016c0e101dd00760e880310486099c13280851771003e2108605189e089c2f584210dd6188402384ab0a02063410984bd01f500066df8b510146012c14d81930096047c5a88205014600040078dbf044e169c675825880032d4400e800103ee012c1088205023e0b0c06f802d00da157c022815d051900760078dbf16a203cc04f8001004611640fb81fd0096084400e83ef0b4e16e42d485a5044e064c0d9827900d9007612582e119ae015c020801d10fa18dc078409f801e17142dd8001018a090c02380c901722d440fe824d03d10106056819a801f03cc5a88bfb021a027c006800f008a057c06381bd009601040df41bd82be2d446df809f008a028c0eb829a818f116412a818f018e06f4215823309020d9212ac0cb0e3e06f40fb81a8837b032c0fb818784aa1e520afc09f008a011c5a881f7030d031e065815f018d061e03681870a3e06f4051826b0dd60d3a135c18f023e09661cd80bc813f2d4412c80cb022e07dc04f824884b309640fb8117013e06a212cc11704b207dc5e58269013e2f4212cc1f704ca099c08b8bbb013f02e404f4117829a052c17380cb0352045c12ac26704ca2eea08bc14d02960b9c06587950351031e50482651421009608f8025075e1e8a062c0f3018a031c01184f481a7045c17880d280b304f402c425184223b92123c391072a07ba122c125019509061658304847b06fc0654239943202a451542378b4e174403a80ea81f703ec087423184c605020f2c4ad03920792106c3e307e206020f8c3af1239072e25d82e882e308a41d683a7075e11a41cd817113760e541988de903e105c60e581710b42111c0968ab5066207c4065833b06f202b40fb8a3d169a01440b18267014a08345ad41cb88d205c4025811f075e01a407c82eb0342072c5b0422583da08861ca8dea84370ba425f84bb1af1073e14f82670616032a0b6c55f045104ee21e839108c9046614380ca82130924065c7e50212032c40f4109819621fc08c87e50482095c3728175106a05b447c40ed82a60e547768073070a107c02940cb8422012c08f80cb075e23ca065c11f044a097402680ed0fca05d420480cb043608c41c3850507360bbc1d680d5072a060438b830902ce160c15583f90441032e02680ed0276032c4ba8109009a047c204839b12f60eb46ab8395027235e43ce88548277102408f822504ba16ac1458505005a065c09d823705c504ee282825d0d7a32942fe85830e2e0eb406a40ed81da084402681cf047225241d2813b105e23ca0e7c1cf074a23ca0e7c21106ce13740e781a1021200b2112c0ed11ad032e0ba80ed1316032c4a540ed81da) (q (ReplayFast.packedGroup 6 0x32a031c2630179017e05780ca80b70d3c065405784c617ba02ac55d0341014e2a180ca8097157406040498aba067a022c305019501062ae8198807b15740cb403b889a032a010c55d004100e62d080ca806f376406540338aba156a017c27d0195009e07c80ca804b15741134019803213dc029401f814a015400c84f6803b048c1ce401b882a107c1bc4015872205ba009c5c90b8a302a007c3b7025e09b2004c4470a2a0d6a001c1230422012c0248015000608040fb800908a6003400d83910286089433b8eed00da145400780fb021e0fc41f783e501fe029400f81d3020600cc280857f01960934710803a801f012c024800303ee0024006801b024601b421c822f0722114c0ab814302ce16e409780230a020edc00e83f51f2a0102006c00303ee0124091800d006e00f2006c00908a6000c0fb82010092012c10881230722003421e867708c63bb4009810f03de0ecc00e80a5001e01b200ec5b900b5003e1d980f70106003a009c3e501fe029407b808300da10ac6268605034e3d22007c42b0c0a1eb2006c003072a0e0c00480a1013a01241088073048e025c011843e8013012c08f83ad0012050c00840098096000c024800905360094194809d014600bc01c40098012012c08f83ad07360ebc00181f70402005402482110246059c0c9806d137214540e088a30f5606740068045044e3bb406e400d8726048c1f883eb01fe058c1c5804101ba003c21540098026012c08f83af074e000c100800902e20e8c0c9891c8013000c10081f70096002409e800d0146049c1aa829a8013004c0258003040201241d181930011004e025811f075a055c0018201084a10a41c1829b05d600741aa40098b7a3aa400e8b4a8007000c013804b023e08441d683a707360ebc10b82b110da26ec4518167138e002409280cb0f62015a004c04b023e0ebc1cd82b1139e035c02b40038006009c024804b023e084408e8a3b075a0e6c1d782170562228c5a88057053e0b5c03b89ce8007000c01380150096047c1088123075a0e6c1d782171146002400980ad151e05fc54840139466289c51485c502fa28b2004c0a901560bcc00485c51449000e013801500960844091801303c6083c14f811f075a0e9c1cd83af042e228c4dd82b10316058406e8193049e273411380030231004e01380150096047c10881230306004c1cd83af1145004e0248389042e146400983df0666062401e8479095e151a02cc8270f9e05d46c488a7114a3f445ae80cb058a21f2013c0150096047c10883ad074e0e6c10b8027041e0a7c339803b01960b34162805900ba209c3e788a716ba21f202ec1df05ca1aec35f8d0100ba1f1440e8d170ff5017603280e3017e166c4aa886516ba26fa02cc2ed05f20dc417e82ff056a059c3cb83f906c500ee08f839b063a0e6c1d3803b0742209c3e781930ece229201dc03b101e1f140c9881b1fa205d440e403b80ca095c17286bb185233540ba88710bc20442013c1f50cee06fc06581f503c6070c0a5804b023e0eb410b839b074e084401382ed05f20dc417e814302ce0c943108065019a0d8c1aa822d07f202fc17f80e51d6e19f2013c04b023e0eb410b839b0422221c0df80cb03ea078c0e1814b0096047c1d6821707360e9c00a802710ca1f140a183250c42019412b8355045a02fc43882a5019d009e1d682a3014e041410c80a9161a2c7c0c28d1e802b017401d80cb03fa012c08f83ad042e07cc0fd81490092084400a817300be009c14d816707260e2c04481ff00b1009e0b9811f075a0524229806302ae019c01384230772320a033cd8908a6048c1c9838b01120ca4465806c80c70eb41cd83a700c6022448c406382e60524013846d0722043c1f880fd08a60e2c0f3812312320d5403680a7016e140415282a30bd621c202fc1fd0096047c1d6821707360e9c0a18918802b11b40a48179002a032c02f817502263884053405f823e0ebc1cd82b1010a0a84053405d8096047c1d680490422017201dc04b023e0eb402482110076017626084c308da017201dc1fb03e6012c08f83ad02920124108846d00be0174252803a80bf0eb40a4812301fe017c08080370241013e16980ca8093012c08f80630422012c0278067008e047c04b83ad074e055c0b5891b07060122033c047023e025c1d6815702ca0e0c1d0404f8096047c0278063875a0592027c04b023e0eb4108804b023e013c03183950741018e021805d81d6043a027c047075a0e9c0b2816b123601241ca8097070501261d7839b074e0dc44dd82d30dca032c43287b1101d01161e584c5006501061c982de80770d4c1814033879600ca01cc44300fd00de255806c806b0ecc70f813e805f109c07a8214803b000409e4011874e07c2002c0110012286c0f58a6903c2295c273800514da00ec2fc807d0456048c53240098096047c0048a69003a1584535401d80820024534800514da00ec2fc801103f2081452b8a2d04ce056c73f4009807600145368a41093a00440f18a57143600d40aa868b070200745168009040638541338a62803b00440f18a5714820014536849d143600d40aa868b070201f40088205037213ac53540118076013c0e38087034a299c02e8a6903f20072002c03b005e29a40028a570022021c0ed8a41034a07e4533801d82da29aa008c02f14d2) (ReplayFast.packedGroup 5 0xe1e38003011a08d2009c22900021bca007c22900020e9c06b8885045200041d6839107360e9c06a8013002e16ac12e85d1078e003c041401780022d7446e4013800208a400483a7009e3f44490400f872a2462004cd89045200040084007845200041d783ad074e04ec48e400396620006003801d0002001c0fc800303c60dea000c14f0452001c000806d0a4a0eb411283910012074407d8003003e003c03f80a7002600aa004c14f04520eb41c8800704220024229801b0086059c0398019002e04fa00dc007029e0024229801b00720c1a00fc0070406000a009c1cf0cde08e2007c2050005001e0148087000e068c1148001006207b4007804100de01c40d680130102158c07781b7046e01fa009c029010e001c0d18229000200c4007803d009201bc03881ad03ea01dc25586eb041a006c07e80130872020c1f782f5003e114c02b401f80ea00dc56040138052021c0038229001e0124037813d01cd003e0438007034608a400080d2800f08a4014800103a2050c007807703ee001c0ec8078801f001c014800103a2050c114806d009600b2003c02900022cf40e84001801e0084000800700da02141bd40018452003c0098059003e003c00484a1035e000400184bb006601ec0294001888e003c1bc8331027a000409b4007801e048c0038306804306bc043401f801e171400780210942080c00f402180d608a422b84471b821094214802100060de200fc5c5022e134a002c25700ca0012007c2290326014401280590012003c0d8801f005e041400d837b060e128401cc03f003201ca017c1b102a5007e0a98114801f01640288229001e170c01580090326009401c8447040a000414080030942364c00d808f0dd6349400f400f80b200240c9822900a2009401485c3020e003c0178205000207040018d93003d00be114805b088e00bc0c9805d0736018a02ec1ed1ac2128403e405b80b20842000c0f3025a00041aa4059810e06c4118802e80a308a40178f7b075e0144034818e80a300e402c82291ef60ebc1cd83ad03fa01440ac82110442228a028c1b100a20414039803f060d016611483ad07360ebc7bd802f032607b41588169139900962298457004900be017822880730694043801c805f00bc1d6803900a708140f640398112022c017806709760024019402f811602241d6839b004e070400186eb00b600bc0298211063a00e409e829f048a0d9c02e8058811f109c1bc408b847a02261d680d5010d00060958000810b07e400140838722060203fc55d0eb901f62ae821a80f715740e5405d80ba032a034c26300d101de2ae81c880eb0d8406540678416))) (q (ReplayFast.packedGroup 3 0x85c1018044800708a40008009087a0eb41c880070272114c011839b074e003c40989bf138a21ac1ca8767019a009c00280d5040e060403080710006256412982a718e2033c1fc80bf001a246c2ab800a800b08a400083a7001e204c003813910d610f41d6839108c600244e28767073626fc22980231142095c032801312b20a9c06880cf07f202fc48d839716963a940b580050b6e03b2009c015009d003e0078012802b000411485ab004e0eb41ca8391087a114c00b8015040e129402383c7006a04bc138803b00be108a00bc03f01d9004e1148001074e1faa001c0010b5609740018716801f001c09c800f0025) (q (ReplayFast.packedGroup 2 0x1540ee4003845200040018007000a05d4001400585661e9409e40038452000400882290002001c0048023075a0e6c1d38139000609841b8837d06d60a44066821106ee0194002801310ae3adc09983d10cfa14d40728191017e025a002c00104520e9c148839b06e20eb41b48145047635d411f80910446) (ReplayFast.packedGroup 0 0x8a400083a70006013400380051241001e0008229074e0db2002c0010452))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21097 : (runProg 6 (evenMask 217) (s21097,get4 s21097 0) p21097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h40 h64 h70 h76 h78 h87 h88 h90 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21097 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5011 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z6438,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u107 Z2269 107),(R Z3182 u64 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z5342 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1518,Z6858,Z1518,Z1518⟩,(R u113 Z2515 113),Z3460⟩,⟨⟨(R u109 Z663 109),(R (R Z5611 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7033 u64 64) u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2743,Z3823⟩,⟨⟨Z993,Z5739,Z993,Z993⟩,⟨(R (R Z1995 u70 70) u104 104),Z7444,(R (R Z1995 u70 70) u104 104),(R (R Z1995 u70 70) u104 104)⟩,Z2942,Z4496⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5046 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R Z6724 u70 70),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,(R u109 Z2323 109),Z3210⟩,⟨⟨(R u87 Z345 87),Z5396,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1573,(R (R Z6918 u16 16) u70 70),Z1573,Z1573⟩,(R u113 Z2549 113),Z3506⟩,⟨⟨(R Z747 u16 16),(R (R Z5630 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,(R Z7151 u64 64),Z1778,Z1778⟩,Z2777,Z3883⟩,⟨⟨(R u88 Z1026 88),Z5789,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u40 (R u8 Z2062 8) 40),Z7513,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,(R u43 Z3016 43),Z4624⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5242 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1387,Z6783,Z1387,Z1387⟩,(R u109 Z2361 109),Z3292⟩,⟨⟨Z463,Z5447,Z463,Z463⟩,⟨(R u87 Z1607 87),(R Z6939 u70 70),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2605 113),Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5652 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1867,(R Z7322 u16 16),Z1867,Z1867⟩,(R Z2810 u23 23),Z4252⟩,⟨⟨(R u87 Z1071 87),Z5828,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2177,Z7598,Z2177,Z2177⟩,(R u124 Z3093 124),(R Z4927 u76 76)⟩⟩,⟨⟨⟨Z141,Z5277,Z141,Z141⟩,⟨(R (R Z1460 u76 76) u90 90),Z6839,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,Z2480,Z3319⟩,⟨⟨Z579,(R (R Z5593 u26 26) u90 90),Z579,Z579⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6992 u70 70),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2677,Z3760⟩,⟨⟨Z936,Z5709,Z936,Z936⟩,⟨(R u109 Z1931 109),(R (R Z7394 u16 16) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u40 Z2843 40),(R (R Z4432 u26 26) u90 90)⟩,⟨⟨(R u88 Z1122 88),Z6118,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u107 Z2229 107),Z7777,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3121 45),(R Z4962 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5023 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1190 87),(R Z6530 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u124 (R u107 Z2274 107) 124),Z3189⟩,⟨⟨(R Z244 u70 70),(R (R Z5346 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1528,(R Z6877 u64 64),Z1528,Z1528⟩,(R u113 Z2521 113),Z3467⟩,⟨⟨(R u78 Z703 78),(R (R Z5616 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1731,Z7078,Z1731,Z1731⟩,Z2754,Z3842⟩,⟨⟨Z1003,Z5749,Z1003,Z1003⟩,⟨(R Z2047 u104 104),Z7454,(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R (R Z2968 u26 26) u60 60),Z4524⟩⟩,⟨⟨⟨Z35,Z5207,Z35,Z35⟩,⟨Z1292,Z6734,Z1292,Z1292⟩,(R u109 Z2327 109),(R Z3235 u64 64)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (R Z5431 u26 26) u90 90),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1579,(R (R Z6924 u16 16) u70 70),Z1579,Z1579⟩,(R u113 Z2553 113),Z3521⟩,⟨⟨Z755,(R (R Z5634 u26 26) u90 90),Z755,Z755⟩,⟨Z1782,Z7193,Z1782,Z1782⟩,Z2781,(R (R (R Z4072 u26 26) u76 76) u90 90)⟩,⟨⟨Z1030,Z5794,Z1030,Z1030⟩,⟨(R u40 Z2066 40),Z7534,(R u40 Z2066 40),(R u40 Z2066 40)⟩,(R u124 (R u107 Z3033 107) 124),Z4648⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1409,Z6790,Z1409,Z1409⟩,(R u109 (R u78 Z2365 78) 109),(R u124 Z3296 124)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5463,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1611,(R (R Z6945 u64 64) u70 70),Z1611,Z1611⟩,(R Z2650 u60 60),Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5661,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1884 u104 104),(R Z7328 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2819,(R (R Z4317 u26 26) u90 90)⟩,⟨⟨Z1093,Z5839,Z1093,Z1093⟩,⟨Z2202,(R Z7604 u64 64),Z2202,Z2202⟩,(R u124 Z3098 124),(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5290,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1471,Z6844,Z1471,Z1471⟩,(R Z2485 u104 104),Z3351⟩,⟨⟨(R Z590 u16 16),(R (R Z5598 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1654,(R Z7004 u70 70),Z1654,Z1654⟩,(R u49 Z2692 49),Z3765⟩,⟨⟨Z960,Z5715,Z960,Z960⟩,⟨(R u40 Z1944 40),Z7406,(R u40 Z1944 40),(R u40 Z1944 40)⟩,Z2867,(R (R Z4449 u26 26) u90 90)⟩,⟨⟨(R u88 Z1132 88),Z6314,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u107 Z2234 107),Z7791,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3141 109),(R (R (R Z4982 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5032 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z6626 u64 64),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,(R u45 Z2311 45),Z3199⟩,⟨⟨Z300,(R (R Z5351 u26 26) u90 90),Z300,Z300⟩,⟨Z1549,(R Z6887 u70 70),Z1549,Z1549⟩,(R u49 Z2525 49),Z3493⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R Z5620 u26 26) u90 90),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1756,Z7128,Z1756,Z1756⟩,Z2768,Z3868⟩,⟨⟨(R Z1014 u24 24),Z5764,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u40 (R u8 Z2053 8) 40),Z7459,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,Z2978,Z4552⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5218,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1304 u90 90),Z6740,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2332 45),Z3239⟩,⟨⟨Z406,(R (R Z5435 u26 26) u90 90),Z406,Z406⟩,⟨Z1588,(R (R Z6929 u16 16) u70 70),Z1588,Z1588⟩,(R u113 Z2557 113),Z3575⟩,⟨⟨Z774,(R (R Z5639 u26 26) u90 90),Z774,Z774⟩,⟨(R u107 Z1827 107),(R Z7294 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2785,(R (R Z4202 u26 26) u90 90)⟩,⟨⟨(R u88 Z1034 88),Z5802,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7558,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3042 107),Z4688⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5259,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1418,Z6801,Z1418,Z1418⟩,(R u45 (R u43 Z2395 43) 45),(R u124 Z3303 124)⟩,⟨⟨(R u43 Z522 43),Z5484,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u87 Z1615 87),(R Z6961 u70 70),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u124 Z2662 124),Z3641⟩,⟨⟨Z906,Z5671,Z906,Z906⟩,⟨(R Z1888 u104 104),(R (R Z7352 u16 16) u64 64),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u87 Z2823 87),Z4328⟩,⟨⟨Z1102,Z5848,Z1102,Z1102⟩,⟨(R u43 Z2213 43),(R Z7711 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z3102 124),(R Z4946 u76 76)⟩⟩,⟨⟨⟨Z183,Z5297,Z183,Z183⟩,⟨Z1500,Z6848,Z1500,Z1500⟩,(R u113 Z2506 113),Z3372⟩,⟨⟨(R u45 Z634 45),(R (R Z5602 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1663,(R Z7011 u70 70),Z1663,Z1663⟩,(R u113 Z2713 113),Z3794⟩,⟨⟨(R u87 Z969 87),Z5727,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1962,Z7413,Z1962,Z1962⟩,(R u88 Z2879 88),(R (R Z4454 u26 26) u90 90)⟩,⟨⟨(R Z1146 u70 70),Z6406,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u107 Z2239 107),Z7798,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3150 109),(R (R (R Z4986 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5038 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z6718 u70 70),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,(R u109 Z2316 109),Z3206⟩,⟨⟨(R u87 Z340 87),Z5375,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u78 Z1561 78),(R Z6897 u70 70),(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R u49 Z2529 49),Z3500⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5625 u26 26) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1771,Z7141,Z1771,Z1771⟩,Z2772,Z3878⟩,⟨⟨(R u88 Z1021 88),Z5769,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u40 (R u8 Z2058 8) 40),(R Z7482 u64 64),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,Z2989,Z4604⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5238 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1361,(R Z6770 u16 16),Z1361,Z1361⟩,(R u109 Z2357 109),Z3261⟩,⟨⟨(R u65 Z440 65),(R (R Z5439 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1603 87),(R Z6935 u70 70),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2588 49),Z3613⟩,⟨⟨(R u78 Z807 78),(R (R Z5645 u26 26) u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u40 Z1850 40),(R (R Z7306 u16 16) u64 64),(R u40 Z1850 40),(R u40 Z1850 40)⟩,Z2795,Z4224⟩,⟨⟨(R Z1065 u23 23),Z5813,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7583,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 Z3083 124),Z4708⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5269,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1437 u26 26) u60 60),Z6809,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,(R u109 (R u107 Z2421 107) 109),(R u124 Z3308 124)⟩,⟨⟨(R u107 Z556 107),(R (R Z5588 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1621,(R Z6967 u70 70),Z1621,Z1621⟩,(R u124 Z2669 124),Z3735⟩,⟨⟨(R Z931 u90 90),Z5686,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1918 109),(R (R Z7369 u16 16) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u87 Z2833 87),(R (R Z4424 u26 26) u90 90)⟩,⟨⟨Z1112,(R Z6050 u70 70),Z1112,Z1112⟩,⟨(R u43 Z2221 43),(R Z7765 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u45 Z3108 45),(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z5309,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1514,Z6853,Z1514,Z1514⟩,(R u113 Z2510 113),Z3395⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5607 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u88 Z1668 88),(R (R Z7021 u64 64) u70 70),(R u88 Z1668 88),(R u88 Z1668 88)⟩,(R u113 Z2725 113),Z3813⟩,⟨⟨Z986,Z5734,Z986,Z986⟩,⟨(R (R Z1991 u70 70) u104 104),Z7419,(R (R Z1991 u70 70) u104 104),(R (R Z1991 u70 70) u104 104)⟩,Z2893,(R (R Z4466 u26 26) u90 90)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z6418,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,(R u43 Z2246 43),Z3176,(R Z4993 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5013 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z6442,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,(R u107 Z2270 107),(R Z3184 u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z5343 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1519,(R Z6862 u64 64),Z1519,Z1519⟩,(R u113 Z2516 113),Z3462⟩,⟨⟨(R u109 Z664 109),(R (R Z5612 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7053 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2748,Z3825⟩,⟨⟨Z997,Z5745,Z997,Z997⟩,⟨(R Z2043 u104 104),Z7448,(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2946,Z4498⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5195 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1254,(R Z6727 u70 70),Z1254,Z1254⟩,(R u109 Z2324 109),Z3211⟩,⟨⟨(R u87 Z346 87),Z5398,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1575,(R (R Z6919 u16 16) u70 70),Z1575,Z1575⟩,(R u113 Z2550 113),Z3510⟩,⟨⟨(R Z748 u16 16),(R (R Z5631 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,(R Z7175 u16 16),Z1779,Z1779⟩,Z2778,Z3885⟩,⟨⟨(R u88 Z1027 88),Z5790,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u40 Z2063 40),Z7522,(R u40 Z2063 40),(R u40 Z2063 40)⟩,(R u43 Z3018 43),Z4630⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5243 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1388,Z6784,Z1388,Z1388⟩,(R u109 (R u78 Z2362 78) 109),Z3293⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5455,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1608,(R Z6941 u70 70),Z1608,Z1608⟩,(R u113 Z2617 113),Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5653,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,(R Z7323 u16 16),Z1877,Z1877⟩,Z2815,Z4292⟩,⟨⟨(R u87 Z1072 87),Z5830,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2178,Z7600,Z2178,Z2178⟩,(R u124 Z3095 124),(R Z4929 u76 76)⟩⟩,⟨⟨⟨(R u8 Z154 8),Z5283,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1466,Z6840,Z1466,Z1466⟩,(R Z2482 u104 104),Z3322⟩,⟨⟨(R Z586 u16 16),(R (R Z5594 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z7000 u64 64) u70 70),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,Z2681,Z3762⟩,⟨⟨(R Z957 u23 23),Z5710,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1936 109),Z7398,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u40 Z2846 40),(R (R Z4444 u26 26) u90 90)⟩,⟨⟨(R u88 Z1125 88),Z6182,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u107 Z2230 107),(R Z7781 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3134 109),(R (R (R Z4979 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5024 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1193 87),(R Z6597 u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u124 (R u107 Z2276 107) 124),Z3193⟩,⟨⟨(R u8 Z250 8),(R (R Z5347 u26 26) u90 90),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1534,(R Z6880 u64 64),Z1534,Z1534⟩,Z2522,Z3488⟩,⟨⟨(R u78 Z709 78),(R (R Z5617 u26 26) u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1742,Z7086,Z1742,Z1742⟩,Z2757,Z3854⟩,⟨⟨Z1004,Z5752,Z1004,Z1004⟩,⟨Z2048,Z7456,Z2048,Z2048⟩,(R (R Z2970 u26 26) u60 60),Z4538⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5209 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1293,Z6735,Z1293,Z1293⟩,(R u109 Z2328 109),(R Z3236 u64 64)⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R (R Z5432 u26 26) u90 90),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1582,(R (R Z6925 u16 16) u70 70),Z1582,Z1582⟩,(R u113 Z2554 113),Z3524⟩,⟨⟨Z758,(R (R Z5636 u26 26) u90 90),Z758,Z758⟩,⟨(R u107 Z1815 107),Z7218,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2782,Z4192⟩,⟨⟨Z1031,Z5796,Z1031,Z1031⟩,⟨(R u40 (R u8 Z2067 8) 40),Z7535,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,(R u124 (R u107 Z3035 107) 124),Z4654⟩⟩,⟨⟨⟨(R Z87 u70 70),Z5248,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1411,(R Z6792 u64 64),Z1411,Z1411⟩,(R u45 (R u43 Z2383 43) 45),(R u124 Z3297 124)⟩,⟨⟨Z512,Z5473,Z512,Z512⟩,⟨(R u87 Z1612 87),(R Z6950 u70 70),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2651,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5662,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1885 u104 104),(R Z7330 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u87 Z2820 87),(R (R Z4318 u26 26) u90 90)⟩,⟨⟨Z1095,Z5843,Z1095,Z1095⟩,⟨Z2203,(R Z7611 u64 64),Z2203,Z2203⟩,(R u124 Z3099 124),(R (R (R Z4939 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z161,Z5291,Z161,Z161⟩,⟨Z1477,Z6845,Z1477,Z1477⟩,(R u49 Z2490 49),Z3352⟩,⟨⟨(R Z591 u16 16),(R (R Z5599 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u88 Z1656 88),(R Z7005 u70 70),(R u88 Z1656 88),(R u88 Z1656 88)⟩,(R u49 Z2694 49),Z3767⟩,⟨⟨(R Z962 u23 23),Z5716,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u40 Z1955 40),Z7408,(R u40 Z1955 40),(R u40 Z1955 40)⟩,(R u88 Z2870 88),(R (R Z4450 u26 26) u90 90)⟩,⟨⟨(R u88 Z1134 88),Z6316,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u107 Z2235 107),(R Z7793 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3143 109),(R (R (R Z4983 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5035 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z6715 u16 16) u70 70),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,(R u45 Z2312 45),Z3202⟩,⟨⟨(R u8 Z309 8),Z5372,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u78 Z1553 78),(R Z6888 u70 70),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u49 Z2526 49),Z3495⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R Z5621 u26 26) u90 90),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1768,Z7137,Z1768,Z1768⟩,Z2769,Z3873⟩,⟨⟨(R Z1015 u24 24),Z5766,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u40 Z2054 40),(R Z7460 u64 64),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u124 Z2983 124),Z4592⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5235 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1305 u90 90),(R Z6747 u64 64),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u45 Z2335 45),Z3255⟩,⟨⟨(R u1 Z414 1),(R (R Z5436 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1591,(R (R Z6930 u16 16) u70 70),Z1591,Z1591⟩,(R u113 Z2558 113),Z3578⟩,⟨⟨Z775,(R (R Z5641 u26 26) u90 90),Z775,Z775⟩,⟨(R u107 Z1828 107),(R Z7298 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2786,(R (R Z4204 u26 26) u90 90)⟩,⟨⟨Z1039,Z5803,Z1039,Z1039⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7560 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3044 107),Z4692⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5264,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1419,Z6803,Z1419,Z1419⟩,(R u109 (R u107 Z2409 107) 109),Z3304⟩,⟨⟨(R u43 Z531 43),Z5490,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1616 87),(R Z6962 u70 70),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u124 Z2663 124),Z3708⟩,⟨⟨(R Z907 u26 26),Z5676,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1889 u104 104),(R Z7358 u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u87 Z2828 87),(R (R Z4421 u26 26) u90 90)⟩,⟨⟨Z1103,Z5855,Z1103,Z1103⟩,⟨(R u43 Z2214 43),Z7733,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z3103 124),(R Z4947 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5301,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1501,Z6849,Z1501,Z1501⟩,(R u113 Z2507 113),Z3375⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5603 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u88 Z1665 88),(R Z7012 u70 70),(R u88 Z1665 88),(R u88 Z1665 88)⟩,(R u113 Z2714 113),Z3799⟩,⟨⟨(R u87 Z979 87),Z5728,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1975,Z7414,Z1975,Z1975⟩,(R u88 Z2881 88),(R (R Z4456 u26 26) u90 90)⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z6410,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u107 Z2240 107),(R Z7829 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3151 109),(R (R (R Z4987 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5040 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u87 Z1236 87) 88),(R Z6721 u70 70),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,(R u109 Z2317 109),Z3207⟩,⟨⟨Z341,Z5384,Z341,Z341⟩,⟨(R u78 Z1565 78),(R (R Z6901 u16 16) u70 70),(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u49 Z2530 49),Z3501⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R (R Z5626 u26 26) u90 90),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1772,Z7142,Z1772,Z1772⟩,Z2774,Z3880⟩,⟨⟨(R u88 Z1022 88),Z5773,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u40 (R u8 Z2059 8) 40),Z7483,(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,(R Z2997 u90 90),Z4608⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5239 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1362,(R Z6775 u16 16),Z1362,Z1362⟩,(R u109 Z2358 109),Z3262⟩,⟨⟨(R u65 Z446 65),(R (R Z5441 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1604,(R Z6936 u70 70),Z1604,Z1604⟩,(R u113 Z2602 113),Z3614⟩,⟨⟨(R u78 Z819 78),(R (R Z5646 u26 26) u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1853,(R Z7307 u16 16),Z1853,Z1853⟩,Z2801,Z4236⟩,⟨⟨Z1067,Z5818,Z1067,Z1067⟩,⟨Z2155,(R Z7587 u64 64),Z2155,Z2155⟩,(R u124 Z3085 124),Z4716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5270,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u124 Z1446 124),Z6811,(R u124 Z1446 124),(R u124 Z1446 124)⟩,Z2435,(R u124 Z3309 124)⟩,⟨⟨(R u107 Z557 107),(R (R Z5589 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1625,(R Z6968 u70 70),Z1625,Z1625⟩,(R u124 Z2671 124),Z3756⟩,⟨⟨Z932,Z5688,Z932,Z932⟩,⟨(R u109 Z1924 109),(R (R Z7376 u16 16) u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2834,(R (R Z4426 u26 26) u90 90)⟩,⟨⟨Z1113,(R Z6066 u70 70),Z1113,Z1113⟩,⟨(R u43 Z2224 43),Z7769,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3115 45),(R Z4957 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5314 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1515,Z6854,Z1515,Z1515⟩,(R u113 Z2511 113),Z3417⟩,⟨⟨(R u109 Z657 109),(R (R Z5608 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u88 Z1669 88),(R Z7027 u70 70),(R u88 Z1669 88),(R u88 Z1669 88)⟩,(R u113 Z2726 113),Z3816⟩,⟨⟨Z989,Z5736,Z989,Z989⟩,⟨(R (R Z1992 u70 70) u104 104),Z7420,(R (R Z1992 u70 70) u104 104),(R (R Z1992 u70 70) u104 104)⟩,(R u49 Z2902 49),(R (R Z4468 u26 26) u90 90)⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z6422,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u43 Z2247 43),(R Z3179 u64 64),(R Z4995 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5014 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z6446 u64 64),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u124 (R u107 Z2271 107) 124),Z3186⟩,⟨⟨(R u65 Z237 65),(R (R Z5344 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1521,Z6874,Z1521,Z1521⟩,(R u113 Z2517 113),Z3463⟩,⟨⟨(R u78 Z698 78),(R (R Z5613 u26 26) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7067 u16 16) u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2749,Z3829⟩,⟨⟨Z998,Z5746,Z998,Z998⟩,⟨(R Z2044 u104 104),(R Z7452 u64 64),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2952,Z4500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1273,(R (R Z6730 u64 64) u70 70),Z1273,Z1273⟩,(R u109 Z2325 109),(R Z3232 u64 64)⟩,⟨⟨(R Z348 u72 72),Z5401,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1576,(R (R Z6922 u16 16) u70 70),Z1576,Z1576⟩,(R u113 Z2551 113),Z3517⟩,⟨⟨(R Z749 u16 16),(R (R Z5632 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,(R Z7184 u16 16),Z1780,Z1780⟩,Z2779,Z3886⟩,⟨⟨(R u88 Z1028 88),Z5791,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u40 (R u8 Z2064 8) 40),Z7526,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,(R u124 (R u107 Z3028 107) 124),Z4632⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5245 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1407,Z6786,Z1407,Z1407⟩,(R u109 Z2363 109),Z3294⟩,⟨⟨(R u78 Z492 78),Z5457,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u87 Z1609 87),(R Z6942 u70 70),(R u87 Z1609 87),(R u87 Z1609 87)⟩,Z2626,Z3619⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5658,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,(R Z7325 u16 16),Z1879,Z1879⟩,(R u87 Z2817 87),Z4308⟩,⟨⟨(R u87 Z1082 87),Z5837,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2195,Z7601,Z2195,Z2195⟩,(R u124 Z3096 124),(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5285,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1467,Z6841,Z1467,Z1467⟩,(R Z2483 u104 104),Z3325⟩,⟨⟨(R Z587 u16 16),(R (R Z5596 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z7001 u70 70),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u49 Z2682 49),Z3763⟩,⟨⟨(R Z958 u23 23),Z5711,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1939,Z7401,Z1939,Z1939⟩,(R u40 Z2852 40),(R (R Z4446 u26 26) u90 90)⟩,⟨⟨Z1128,(R Z6242 u16 16),Z1128,Z1128⟩,⟨(R u107 Z2232 107),Z7787,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3137 109),(R (R (R Z4980 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5027 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1194 87),(R Z6598 u64 64),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u45 Z2300 45),Z3195⟩,⟨⟨(R u8 Z263 8),(R (R Z5348 u26 26) u90 90),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z6885 u16 16) u70 70),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,(R u49 Z2523 49),Z3489⟩,⟨⟨(R u78 Z710 78),(R (R Z5618 u26 26) u90 90),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1754,Z7087,Z1754,Z1754⟩,Z2759,Z3861⟩,⟨⟨Z1005,Z5761,Z1005,Z1005⟩,⟨(R u40 Z2051 40),Z7457,(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R u124 Z2973 124),Z4540⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1301 u90 90),Z6738,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u45 Z2330 45),Z3237⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R (R Z5433 u26 26) u90 90),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1584,(R (R Z6927 u16 16) u70 70),Z1584,Z1584⟩,(R u113 Z2555 113),Z3553⟩,⟨⟨Z772,(R (R Z5637 u26 26) u90 90),Z772,Z772⟩,⟨(R u107 Z1818 107),(R Z7264 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2783,Z4194⟩,⟨⟨(R u88 Z1032 88),Z5797,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z7538 u64 64),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,(R u107 Z3037 107),Z4676⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5257,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1412,Z6796,Z1412,Z1412⟩,(R u45 (R u43 Z2393 43) 45),(R u124 Z3301 124)⟩,⟨⟨(R u43 Z519 43),Z5482,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1613 87),(R (R Z6958 u64 64) u70 70),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R Z2652 u60 60),Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5664,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1886 u104 104),(R (R Z7331 u16 16) u64 64),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2821,(R (R Z4320 u26 26) u90 90)⟩,⟨⟨Z1100,Z5845,Z1100,Z1100⟩,⟨Z2204,(R Z7629 u64 64),Z2204,Z2204⟩,(R u124 Z3100 124),(R Z4941 u76 76)⟩⟩,⟨⟨⟨Z165,Z5293,Z165,Z165⟩,⟨Z1497,Z6846,Z1497,Z1497⟩,(R u49 Z2496 49),Z3357⟩,⟨⟨Z618,(R (R Z5600 u26 26) u90 90),Z618,Z618⟩,⟨(R u88 Z1659 88),(R Z7006 u70 70),(R u88 Z1659 88),(R u88 Z1659 88)⟩,(R u113 Z2708 113),Z3773⟩,⟨⟨(R u87 Z967 87),Z5721,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u40 Z1956 40),(R Z7410 u64 64),(R u40 Z1956 40),(R u40 Z1956 40)⟩,(R u88 Z2873 88),(R (R Z4451 u26 26) u90 90)⟩,⟨⟨(R u88 Z1136 88),(R Z6348 u64 64),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u107 Z2237 107),(R Z7795 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3145 109),(R (R (R Z4984 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5036 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z6716 u70 70),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,(R u109 Z2314 109),Z3204⟩,⟨⟨Z315,Z5373,Z315,Z315⟩,⟨(R u78 Z1555 78),(R Z6892 u70 70),(R u78 Z1555 78),(R u78 Z1555 78)⟩,(R u49 Z2527 49),Z3496⟩,⟨⟨(R u78 Z720 78),(R (R Z5623 u26 26) u90 90),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1769,Z7138,Z1769,Z1769⟩,Z2770,Z3874⟩,⟨⟨(R u88 Z1016 88),Z5767,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u40 (R u8 Z2056 8) 40),Z7479,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,(R u124 Z2984 124),Z4596⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5236 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1306,Z6755,Z1306,Z1306⟩,(R u45 Z2337 45),Z3258⟩,⟨⟨(R u65 Z434 65),(R (R Z5437 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1600 87),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u49 Z2576 49),Z3585⟩,⟨⟨Z776,(R (R Z5642 u26 26) u90 90),Z776,Z776⟩,⟨Z1837,(R Z7303 u16 16),Z1837,Z1837⟩,Z2787,Z4206⟩,⟨⟨Z1042,Z5809,Z1042,Z1042⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7563 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3045 107),Z4702⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5266,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1421,(R Z6805 u64 64),Z1421,Z1421⟩,(R u109 (R u107 Z2419 107) 109),Z3305⟩,⟨⟨(R u107 Z551 107),Z5499,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1617,(R Z6963 u70 70),Z1617,Z1617⟩,(R u124 Z2665 124),Z3713⟩,⟨⟨(R Z908 u26 26),Z5680,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1890,(R Z7362 u16 16),Z1890,Z1890⟩,(R u87 Z2831 87),(R (R Z4422 u26 26) u90 90)⟩,⟨⟨Z1104,Z5864,Z1104,Z1104⟩,⟨(R u43 Z2217 43),Z7737,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u124 Z3104 124),(R (R (R Z4953 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5303,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1510,Z6851,Z1510,Z1510⟩,(R u113 Z2508 113),Z3378⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5604 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u88 Z1666 88),(R Z7013 u70 70),(R u88 Z1666 88),(R u88 Z1666 88)⟩,(R u113 Z2718 113),Z3800⟩,⟨⟨(R u87 Z980 87),Z5730,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1986,Z7415,Z1986,Z1986⟩,(R u88 Z2884 88),(R (R Z4462 u26 26) u90 90)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z6414,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u107 Z2241 107),(R Z7845 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3153,(R (R (R Z4989 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5041 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1238 88),(R Z6722 u70 70),(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R u109 Z2320 109),Z3208⟩,⟨⟨(R u87 Z342 87),Z5385,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1567 u90 90),(R Z6908 u70 70),(R Z1567 u90 90),(R Z1567 u90 90)⟩,(R u49 Z2531 49),Z3503⟩,⟨⟨Z724,(R (R Z5627 u26 26) u90 90),Z724,Z724⟩,⟨Z1774,(R Z7144 u64 64),Z1774,Z1774⟩,Z2775,Z3881⟩,⟨⟨Z1023,Z5784,Z1023,Z1023⟩,⟨(R u40 Z2060 40),(R Z7485 u64 64),(R u40 Z2060 40),(R u40 Z2060 40)⟩,Z2999,Z4616⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5240 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1365,(R (R Z6778 u16 16) u64 64),Z1365,Z1365⟩,(R u109 (R u78 Z2359 78) 109),Z3263⟩,⟨⟨Z455,(R (R Z5442 u26 26) u90 90),Z455,Z455⟩,⟨Z1605,(R Z6937 u70 70),Z1605,Z1605⟩,(R u113 Z2603 113),Z3615⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R Z5648 u26 26) u90 90),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u40 Z1856 40),(R Z7316 u16 16),(R u40 Z1856 40),(R u40 Z1856 40)⟩,Z2804,Z4240⟩,⟨⟨(R Z1068 u23 23),Z5819,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2175,Z7588,Z2175,Z2175⟩,(R u124 Z3089 124),Z4732⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5273,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u124 Z1448 124),Z6829,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u40 Z2446 40),Z3314⟩,⟨⟨(R u107 Z558 107),(R (R Z5590 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1626,(R (R Z6970 u64 64) u70 70),Z1626,Z1626⟩,(R u124 Z2672 124),Z3758⟩,⟨⟨(R Z933 u90 90),Z5689,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1925 109),(R Z7379 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2840,(R (R Z4428 u26 26) u90 90)⟩,⟨⟨Z1114,(R Z6068 u70 70),Z1114,Z1114⟩,⟨(R u107 Z2226 107),Z7772,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3117 45),(R Z4958 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5340 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1516,(R Z6855 u64 64),Z1516,Z1516⟩,(R u113 Z2512 113),Z3432⟩,⟨⟨(R u109 Z659 109),(R (R Z5609 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u88 Z1671 88),(R (R Z7030 u64 64) u70 70),(R u88 Z1671 88),(R u88 Z1671 88)⟩,Z2731,Z3818⟩,⟨⟨Z991,Z5737,Z991,Z991⟩,⟨(R (R Z1993 u70 70) u104 104),(R Z7422 u64 64),(R (R Z1993 u70 70) u104 104),(R (R Z1993 u70 70) u104 104)⟩,(R u113 Z2928 113),Z4484⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),Z6430,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u43 Z2249 43),(R Z3180 u64 64),(R Z5002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5020 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1188 87),(R Z6448 u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2273 107),Z3188⟩,⟨⟨(R u65 Z239 65),(R (R Z5345 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1523,Z6875,Z1523,Z1523⟩,(R u113 Z2518 113),Z3465⟩,⟨⟨(R u78 Z700 78),(R (R Z5615 u26 26) u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7073,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2750,Z3830⟩,⟨⟨Z999,Z5748,Z999,Z999⟩,⟨(R Z2046 u104 104),Z7453,(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2963,Z4512⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5201,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1278 u26 26),Z6733,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u109 Z2326 109),(R Z3234 u64 64)⟩,⟨⟨(R u8 Z354 8),Z5402,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1578,(R (R Z6923 u16 16) u70 70),Z1578,Z1578⟩,(R u113 Z2552 113),Z3519⟩,⟨⟨Z752,(R (R Z5633 u26 26) u90 90),Z752,Z752⟩,⟨Z1781,Z7189,Z1781,Z1781⟩,Z2780,(R (R (R Z4070 u26 26) u76 76) u90 90)⟩,⟨⟨Z1029,Z5792,Z1029,Z1029⟩,⟨(R u40 (R u8 Z2065 8) 40),(R Z7530 u64 64),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,(R u124 (R u107 Z3031 107) 124),Z4644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5246 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1408,Z6788,Z1408,Z1408⟩,(R u109 (R u78 Z2364 78) 109),(R u124 Z3295 124)⟩,⟨⟨(R u78 Z503 78),Z5460,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1610,(R Z6943 u70 70),Z1610,Z1610⟩,Z2628,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5659,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1883,(R Z7327 u16 16),Z1883,Z1883⟩,Z2818,Z4312⟩,⟨⟨(R u87 Z1083 87),Z5838,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2201,Z7602,Z2201,Z2201⟩,(R u124 Z3097 124),(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5287,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1468,Z6843,Z1468,Z1468⟩,Z2484,Z3328⟩,⟨⟨(R Z588 u16 16),(R (R Z5597 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z7002 u70 70),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,(R u49 Z2688 49),Z3764⟩,⟨⟨(R Z959 u23 23),Z5713,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1943,Z7402,Z1943,Z1943⟩,(R (R Z2862 u24 24) u64 64),(R (R Z4448 u26 26) u90 90)⟩,⟨⟨Z1130,Z6298,Z1130,Z1130⟩,⟨(R u107 Z2233 107),(R Z7790 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3139 109),(R (R (R Z4981 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5029 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1200 87),(R Z6600 u64 64),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u45 Z2301 45),Z3198⟩,⟨⟨(R Z272 u14 14),(R (R Z5350 u26 26) u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u78 Z1548 78),(R Z6886 u70 70),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u49 Z2524 49),Z3491⟩,⟨⟨(R u78 Z713 78),(R (R Z5619 u26 26) u90 90),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1755,Z7098,Z1755,Z1755⟩,Z2762,Z3866⟩,⟨⟨Z1009,Z5763,Z1009,Z1009⟩,⟨(R u40 Z2052 40),Z7458,(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u124 Z2975 124),Z4548⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5214,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1302 u90 90),Z6739,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u45 Z2331 45),Z3238⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z5434 u26 26) u90 90),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1585,(R (R Z6928 u16 16) u70 70),Z1585,Z1585⟩,(R u113 Z2556 113),Z3572⟩,⟨⟨Z773,(R (R Z5638 u26 26) u90 90),Z773,Z773⟩,⟨(R u107 Z1819 107),(R Z7293 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2784,Z4196⟩,⟨⟨(R u88 Z1033 88),Z5798,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u40 (R u8 Z2069 8) 40),Z7557,(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,(R u107 Z3041 107),Z4680⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5258,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1413,Z6797,Z1413,Z1413⟩,(R u45 (R u43 Z2394 43) 45),(R u124 Z3302 124)⟩,⟨⟨(R u43 Z521 43),Z5483,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1614,(R Z6960 u70 70),Z1614,Z1614⟩,(R u124 Z2659 124),Z3639⟩,⟨⟨Z883,Z5665,Z883,Z883⟩,⟨Z1887,(R Z7349 u16 16),Z1887,Z1887⟩,(R u87 Z2822 87),Z4326⟩,⟨⟨Z1101,Z5846,Z1101,Z1101⟩,⟨Z2206,(R Z7704 u64 64),Z2206,Z2206⟩,(R u124 Z3101 124),(R Z4945 u76 76)⟩⟩,⟨⟨⟨Z177,Z5296,Z177,Z177⟩,⟨Z1499,(R Z6847 u64 64),Z1499,Z1499⟩,(R u49 Z2505 49),Z3359⟩,⟨⟨(R u45 Z631 45),(R (R Z5601 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u88 Z1662 88),(R (R Z7008 u64 64) u70 70),(R u88 Z1662 88),(R u88 Z1662 88)⟩,(R u113 Z2712 113),Z3774⟩,⟨⟨(R u87 Z968 87),Z5724,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u40 Z1959 40),Z7412,(R u40 Z1959 40),(R u40 Z1959 40)⟩,(R u88 Z2875 88),(R (R Z4452 u26 26) u90 90)⟩,⟨⟨Z1139,Z6350,Z1139,Z1139⟩,⟨(R u107 Z2238 107),(R Z7796 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3147 109),(R (R (R Z4985 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5037 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R Z6717 u70 70),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,(R u109 Z2315 109),Z3205⟩,⟨⟨Z318,Z5374,Z318,Z318⟩,⟨(R u78 Z1559 78),(R Z6893 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u49 Z2528 49),Z3498⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R Z5624 u26 26) u90 90),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1770,Z7140,Z1770,Z1770⟩,Z2771,Z3875⟩,⟨⟨(R u88 Z1020 88),Z5768,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u40 Z2057 40),Z7480,(R u40 Z2057 40),(R u40 Z2057 40)⟩,(R u124 Z2986 124),Z4600⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5237 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,(R Z6766 u16 16),Z1360,Z1360⟩,(R u109 Z2356 109),Z3260⟩,⟨⟨(R u65 Z437 65),(R (R Z5438 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1602,(R Z6933 u70 70),Z1602,Z1602⟩,(R u49 Z2579 49),Z3598⟩,⟨⟨(R u78 Z806 78),(R (R Z5643 u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u40 Z1849 40),(R Z7304 u16 16),(R u40 Z1849 40),(R u40 Z1849 40)⟩,Z2792,Z4208⟩,⟨⟨(R Z1063 u23 23),Z5812,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7579,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 Z3079 124),Z4704⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5267,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1430,Z6808,Z1430,Z1430⟩,(R u109 (R u107 Z2420 107) 109),(R u124 Z3307 124)⟩,⟨⟨(R u107 Z554 107),(R (R Z5587 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1618 87),(R Z6966 u70 70),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u124 Z2668 124),Z3733⟩,⟨⟨(R Z930 u90 90),Z5682,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u45 Z1892 45),(R Z7366 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u87 Z2832 87),(R (R Z4423 u26 26) u90 90)⟩,⟨⟨Z1105,Z5978,Z1105,Z1105⟩,⟨(R u43 Z2218 43),(R Z7740 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3105,(R Z4954 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z5305,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1513,Z6852,Z1513,Z1513⟩,(R u113 Z2509 113),Z3380⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5606 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1667,(R (R Z7015 u64 64) u70 70),Z1667,Z1667⟩,(R u113 Z2719 113),Z3810⟩,⟨⟨(R u87 Z981 87),Z5731,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1990 u104 104),Z7418,(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R Z2887 u104 104),(R (R Z4464 u26 26) u90 90)⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),Z6416,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,(R u43 Z2243 43),Z3158,(R (R (R Z4990 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5043 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1240 88),(R Z6723 u70 70),(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u109 Z2322 109),Z3209⟩,⟨⟨(R u87 Z343 87),Z5390,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1572,(R (R Z6917 u16 16) u70 70),Z1572,Z1572⟩,(R u49 Z2532 49),Z3505⟩,⟨⟨(R Z746 u16 16),(R (R Z5628 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,Z7147,Z1775,Z1775⟩,Z2776,Z3882⟩,⟨⟨Z1025,Z5785,Z1025,Z1025⟩,⟨(R u40 Z2061 40),Z7492,(R u40 Z2061 40),(R u40 Z2061 40)⟩,(R u43 Z3011 43),Z4620⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5241 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1383,Z6779,Z1383,Z1383⟩,(R u109 Z2360 109),(R u124 Z3291 124)⟩,⟨⟨Z459,Z5443,Z459,Z459⟩,⟨(R u87 Z1606 87),(R Z6938 u70 70),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2604 113),Z3616⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5649 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,(R Z7321 u16 16),Z1866,Z1866⟩,(R Z2809 u23 23),Z4248⟩,⟨⟨(R u87 Z1070 87),Z5822,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2176,Z7597,Z2176,Z2176⟩,(R u124 Z3091 124),(R (R (R Z4924 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5276,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u124 Z1457 124),Z6830,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R (R Z2458 u16 16) u64 64),Z3317⟩,⟨⟨(R Z559 u76 76),(R (R Z5592 u26 26) u90 90),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6983 u70 70),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,(R u124 Z2674 124),Z3759⟩,⟨⟨(R Z934 u90 90),Z5701,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1930 109),(R Z7388 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2841,(R (R Z4430 u26 26) u90 90)⟩,⟨⟨Z1115,(R (R Z6100 u64 64) u70 70),Z1115,Z1115⟩,⟨(R u107 Z2228 107),(R Z7775 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3119 45),(R Z4959 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5341 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1517,Z6856,Z1517,Z1517⟩,(R u113 Z2513 113),Z3434⟩,⟨⟨(R u109 Z660 109),(R (R Z5610 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1674,(R Z7031 u70 70),Z1674,Z1674⟩,Z2734,Z3820⟩,⟨⟨Z992,Z5738,Z992,Z992⟩,⟨(R Z1994 u70 70),Z7435,(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u113 Z2937 113),Z4492⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z6434,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u43 Z2251 43),(R Z3181 u64 64),(R Z5008 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21097 ok21097)
