import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s18733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113254932529180) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 122606285062156) (lf 99517145063557) (lf 99517145063557)) (node (lf 8191291231262545068174) (lf 15839002680) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3178789)) (node (node (lf 110512261111943) (lf 1144016570537164830) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055131661) (lf 15839518880) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777753) (lf 15838543928) (lf 1777753) (lf 1777753)) (lf 139651064135696)) (node (node (lf 927828394254614662) (lf 1144024268058198060) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3557187621) (lf 130856849883192) (lf 3557187621) (lf 3557187621)) (lf 1990819) (lf 105562780172304)) (node (node (lf 12282175639) (lf 123158188736570) (lf 12282175639) (lf 12282175639)) (node (lf 1613893) (lf 792721504743063564) (lf 1613893) (lf 1613893)) (lf 136905641320661) (lf 6715371531134182948888))) (node (node (node (lf 1335443) (lf 136351656099868) (lf 1335443) (lf 1335443)) (node (lf 819747502366670982) (lf 134154579705868) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912858316945) (lf 8781415881189735350308) (lf 114912858316945) (lf 114912858316945)) (lf 3162419)) (node (node (lf 2885804043) (lf 864785697729773608) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577741) (lf 1071979317867429924) (lf 130304007577741) (lf 130304007577741)) (lf 614427) (lf 139651064250398)) (node (node (lf 88520417992845) (lf 136351924568110) (lf 88520417992845) (lf 88520417992845)) (node (lf 11437512781245968597014) (lf 5239505895649074839560) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 6912794663) (lf 6862963493724590800912)) (node (node (lf 2080612379) (lf 123159128309838) (lf 2080612379) (lf 2080612379)) (node (lf 1646665) (lf 765688909446594572) (lf 1646665) (lf 1646665)) (lf 16577880247) (lf 1144014371111223320))) (node (node (node (lf 11074084997) (lf 954875276826345500) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061861) (lf 129757338517518) (lf 31339370061861) (lf 31339370061861)) (node (lf 1728659) (lf 792724797640802342) (lf 1728659) (lf 1728659)) (lf 3408201)) (node (node (lf 81000834017446539126980612) (lf 864793394311282728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 122606955462698) (lf 61026049777679) (lf 61026049777679)) (lf 15101305045) (lf 139651064447030)) (node (node (lf 114910844690577) (lf 139652204494894) (lf 114910844690577) (lf 114910844690577)) (node (lf 12550824107) (lf 1062939681140015112) (lf 12550824107) (lf 12550824107)) (lf 15772246187) (lf 1116994971833417744)) (node (node (lf 8191075032088930599054) (lf 139653010751560) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893214411) (lf 1062939681542668302) (lf 13893214411) (lf 13893214411)) (lf 17114816751) (lf 139653010358296))) (node (node (node (lf 11208351879) (lf 1116985077168144414) (lf 11208351879) (lf 11208351879)) (node (lf 92919873962120) (lf 116009483894820) (lf 92919873962120) (lf 92919873962120)) (node (lf 103367511432038938879508502) (lf 1098975077510545450) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3391835)) (node (node (lf 17043571204103) (lf 1144027566324695080) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318323159184) (lf 122607358509104) (lf 97318323159184) (lf 97318323159184)) (lf 1013431976446263456) (lf 136353133649996)) (node (node (lf 117110136283283) (lf 136354475704372) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953510047) (lf 129751499735048) (lf 12953510047) (lf 12953510047)) (lf 131407344877774) (lf 774702701744455704)) (node (node (lf 303139) (lf 1004380791356112904) (lf 303139) (lf 303139)) (node (lf 130306155323533) (lf 792714902036152340) (lf 130306155323533) (lf 130306155323533)) (lf 3457297) (lf 900812289282998300)))) (node (node (node (node (lf 1106053) (lf 17046028316) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 950352989259120652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535523156041) (lf 15839002728) (lf 44535523156041) (lf 44535523156041)) (lf 3309861)) (node (node (lf 92919001391241) (lf 139650862923806) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288703013) (lf 1004393987374891044) (lf 3288703013) (lf 3288703013)) (lf 15101272277) (lf 107212987154460)) (node (node (lf 44531361898509) (lf 1144027566593130540) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 129756533653572) (lf 31339638464533) (lf 31339638464533)) (lf 7047258149) (lf 123154966216720)) (node (node (lf 6715326495144419672198) (lf 1117004870256787514) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125908377247941) (lf 6493992581253686394892) (lf 125908377247941) (lf 125908377247941)) (lf 136905641074869) (lf 7600815246673852039192))) (node (node (node (lf 872488965) (lf 954865381221548060) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 1004392886386851854) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724066449) (lf 1062946280088928292) (lf 114912724066449) (lf 114912724066449)) (lf 3178809)) (node (node (lf 13624254603) (lf 837761893560336424) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693907596) (lf 1004399485067329574) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1810635) (lf 116561319460910)) (node (node (lf 97316511015049) (lf 16644571182) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282290327) (lf 7674476113383164837896) (lf 12282290327) (lf 12282290327)) (lf 16577781927) (lf 123154966364176)) (node (node (lf 10671579275) (lf 136353670496340) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877828) (lf 7674638245168773726220) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16712122612) (lf 1144016570134511640))) (node (node (node (lf 13221601413) (lf 954876376337989660) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061833) (lf 950349691261059092) (lf 31339370061833) (lf 31339370061833)) (node (lf 1531272257522515988) (lf 1062947379734790182) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3457357)) (node (node (lf 112711552835723) (lf 1116994973444030504) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189365777) (lf 129756533440554) (lf 26941189365777) (lf 26941189365777)) (lf 778271) (lf 136352529596474)) (node (node (lf 10403094675) (lf 7379535397975390371892) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 7674611221371986198536) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 130307833233612) (lf 136352327925776)) (node (node (lf 106113677910161) (lf 1008922878454431820) (lf 106113677910161) (lf 106113677910161)) (node (lf 8634004080183119200394) (lf 1062942980077600782) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3227907) (lf 810734797835190300))) (node (node (node (lf 1122313) (lf 1144008873955655710) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 116009886548010) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 2023641) (lf 1071986465095663658) (lf 2023641) (lf 2023641)) (lf 3285391)) (node (node (lf 43433863553039) (lf 105564659367980) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284441139) (lf 1071979318672736304) (lf 32439284441139) (lf 32439284441139)) (lf 1925349) (lf 17047486659)) (node (node (lf 810731505810817156) (lf 1008908583326662710) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114292383) (lf 6051171644292049518604) (lf 17114292383) (lf 17114292383)) (lf 909417) (lf 837753097467166744)) (node (node (lf 1351843) (lf 1004399483054063624) (lf 1351843) (lf 1351843)) (node (lf 8117504253868195217548) (lf 792723705108496420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3293461) (lf 136350716461084)))) (node (node (node (node (lf 1597573) (lf 900818886352863260) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 950357387305697292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535523123217) (lf 7674593222366639472676) (lf 44535523123217) (lf 44535523123217)) (lf 3260711)) (node (node (lf 6198790635083801870468) (lf 1144027565653606430) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390292645) (lf 116009483042852) (lf 97318390292645) (lf 97318390292645)) (lf 15101272265) (lf 112163272884252)) (node (node (lf 26939175837705) (lf 837768490630152238) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573461) (lf 15839518824) (lf 134702322573461) (lf 134702322573461)) (lf 15906676901) (lf 1116979578670399504)) (node (node (lf 10330573028832560988180) (lf 139653010636858) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412634141899923931268) (lf 1062939681408450572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9150688575524852891828) (lf 1144008873553002520))) (node (node (node (lf 1409392645) (lf 116561118134300) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 1004396184921784334) (lf 22542605918217) (lf 22542605918217)) (node (lf 941365585509941392) (lf 129753378390052) (lf 941365585509941392) (lf 941365585509941392)) (lf 3178813)) (node (node (lf 13624500363) (lf 136350716510248) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349391) (lf 122606687420454) (lf 26941189349391) (lf 26941189349391)) (lf 2056415) (lf 17047248942)) (node (node (lf 97316510998665) (lf 136352864206894) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772813337) (lf 7231790284410349322248) (lf 31339772813337) (lf 31339772813337)) (lf 13282128667113555558440) (lf 864790094165737488)) (node (node (lf 1946329101) (lf 17047683264) (lf 1946329101) (lf 1946329101)) (node (lf 972891882211819716) (lf 1062957273594757132) (lf 972891882211819716) (lf 972891882211819716)) (lf 16712106200) (lf 139650862874648))) (node (node (node (lf 1105927) (lf 136353669611548) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582280) (lf 1004399483859370004) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8117540287063797563540) (lf 8781532975879558823974) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3539279)) (node (node (lf 112711552835717) (lf 136352328122408) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 134154579951658) (lf 3288702993) (lf 3288702993)) (lf 1826975) (lf 113262785462350)) (node (node (lf 29139004497941) (lf 1116994974249336884) (lf 29139004497941) (lf 29139004497941)) (node (lf 483357) (lf 7674647250169005228040) (lf 483357) (lf 483357)) (lf 1067481769849749676) (lf 1144024266179149840)) (node (node (lf 123705863905425) (lf 139654621397068) (lf 123705863905425) (lf 123705863905425)) (node (lf 1495239061920104516) (lf 8781587005880947834894) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3178761) (lf 123155905757212))) (node (node (node (lf 40134926082057) (lf 6862999530218191224862) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 14161281080) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728663) (lf 96764003024944) (lf 1728663) (lf 1728663)) (lf 3449251)) (node (node (lf 87420906365067) (lf 1116992774689177644) (lf 87420906365067) (lf 87420906365067)) (node (lf 102816619602099) (lf 122607492333618) (lf 102816619602099) (lf 102816619602099)) (lf 1925351) (lf 6862873421732043227152)) (node (node (lf 954862087250813060) (lf 136352328237110) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 139650863120542) (lf 1062927586780364812) (lf 139650863120542) (lf 139650863120542)) (lf 860241) (lf 123155503087640)) (node (node (lf 1351717) (lf 116007604387848) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898083468) (lf 91270202982438) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3375389) (lf 837764092583575580)))) (node (node (node (node (lf 1597575) (lf 837769590141796380) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 122604942589964) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436448785) (lf 765702100364902436) (lf 5436448785) (lf 5436448785)) (lf 3244331)) (node (node (lf 7379454317793767399556) (lf 136354475524126) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130303739125925) (lf 122606553202724) (lf 130303739125925) (lf 130303739125925)) (lf 14564270233) (lf 17047248924)) (node (node (lf 10035389090457605750796) (lf 136351656099886) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134152566751380) (lf 130857723125870) (lf 134152566751380) (lf 134152566751380)) (lf 1099008066820014244) (lf 7379454313390888255504)) (node (node (lf 972865490711134356) (lf 954875284074168396) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13893181639) (lf 8781397853597086302220) (lf 13893181639) (lf 13893181639)) (lf 17114800375) (lf 6862999526919656341528))) (node (node (node (lf 4630683653) (lf 954873077803057180) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 116008006647822) (lf 57727649128487) (lf 57727649128487)) (node (lf 696403) (lf 129753378783268) (lf 696403) (lf 696403)) (lf 3547567)) (node (node (lf 42333143965709) (lf 6863008542915004121128) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060943) (lf 950356289807319082) (lf 61026184060943) (lf 61026184060943)) (lf 1728667) (lf 107215270084660)) (node (node (lf 114910844559501) (lf 136353266909230) (lf 114910844559501) (lf 114910844559501)) (node (lf 1405154423445291032) (lf 87970057486344) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 15906726091) (lf 1144014370574352400)) (node (node (lf 1288081172555055126) (lf 1008919579651063880) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 972891882211819656) (lf 134156257427468) (lf 972891882211819656) (lf 972891882211819656)) (lf 16846315707) (lf 1144026465739309080))) (node (node (node (lf 9597689991) (lf 17047683100) (lf 9597689991) (lf 9597689991)) (node (lf 97318121808009) (lf 116008409694228) (lf 97318121808009) (lf 97318121808009)) (node (lf 729111) (lf 1071986464827228198) (lf 729111) (lf 729111)) (lf 3473749)) (node (node (lf 918828891648401546) (lf 7822338313941447966760) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390276241) (lf 122607358115888) (lf 97318390276241) (lf 97318390276241)) (lf 1013431976714764496) (lf 16644595904)) (node (node (lf 83417800140907063963435012) (lf 139650863104052) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1423169371576303644) (lf 936823496263729160) (lf 1423169371576303644) (lf 1423169371576303644)) (lf 140203773485263) (lf 139653010292752)) (node (node (lf 1008894837821472912) (lf 139653010849876) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 130305886871749) (lf 134151157219348) (lf 130305886871749) (lf 130305886871749)) (lf 3293453) (lf 92362064068636))) (node (node (node (lf 84122371432583) (lf 864793393640194078) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633913990596238000266) (lf 14161281128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 2023623) (lf 134156257722416) (lf 2023623) (lf 2023623)) (lf 3383707)) (node (node (lf 7600770206283894702214) (lf 123158188621868) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061900174174208146) (lf 14160822328) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1990891) (lf 79167924437008)) (node (node (lf 3691241495) (lf 900825491073204282) (lf 3691241495) (lf 3691241495)) (node (lf 565315) (lf 7674512144379207122956) (lf 565315) (lf 565315)) (lf 16577896691) (lf 6862900447727854010392)) (node (node (lf 88255274414891845003001860) (lf 1071979315988381704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100949364644900102929465358) (lf 129753781895210) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3359007) (lf 98959536537628))))) (node (node (node (node (node (lf 90119) (lf 116553870065692) (lf 90119) (lf 90119)) (node (lf 125906229469349) (lf 1004392886252634124) (lf 125906229469349) (lf 125906229469349)) (node (lf 8781650092566125297806) (lf 16375873592) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3195173)) (node (node (lf 84122371432581) (lf 927847086958428190) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251173) (lf 130856850292846) (lf 3020251173) (lf 3020251173)) (node (lf 5973385289) (lf 1071986466840494148) (lf 5973385289) (lf 5973385289)) (lf 107212584484888)) (node (node (lf 1187857) (lf 1117004869317263404) (lf 1187857) (lf 1187857)) (node (lf 3557187605) (lf 16376291384) (lf 3557187605) (lf 3557187605)) (lf 1597603) (lf 900799095143366672)) (node (node (lf 12282159251) (lf 136352328269882) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 129753110642700) (lf 46734412161093) (lf 46734412161093)) (lf 136905641320629) (lf 6862945483724127797272))) (node (node (node (lf 1597587) (lf 139650190983196) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999074) (lf 116009215311886) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 123709085573321) (lf 792723698129174564) (lf 123709085573321) (lf 123709085573321)) (lf 3227955)) (node (node (lf 9597722763) (lf 1144008874626744360) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 950352991003951142) (lf 130303739076749) (lf 130303739076749)) (lf 1558297153620230170) (lf 98966985670702)) (node (node (lf 97316511015053) (lf 139650459451438) (lf 97316511015053) (lf 97316511015053)) (node (lf 11437512780695877238806) (lf 5460866824533992112136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 16577847527) (lf 1116987275251908624)) (node (node (lf 3959660571) (lf 136353267843150) (lf 3959660571) (lf 3959660571)) (node (lf 44535120437257) (lf 1062942979943383052) (lf 44535120437257) (lf 44535120437257)) (lf 17114783927) (lf 7379535382582227583000))) (node (node (node (lf 13221568645) (lf 123158993141788) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 1071972719321268238) (lf 57727649128485) (lf 57727649128485)) (node (lf 1744981) (lf 7674638259462424887334) (lf 1744981) (lf 1744981)) (lf 3424585)) (node (node (lf 81000834017453136196747268) (lf 7527109343968265453608) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11142049619144025096206) (lf 950367284923760682) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 15101305037) (lf 107215270133818)) (node (node (lf 7674638247921714299016) (lf 17047486510) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12550824091) (lf 6494001586253917896712) (lf 12550824091) (lf 12550824091)) (lf 9224444023324234301610) (lf 900825488254631952)) (node (node (lf 88521357598865) (lf 139654621364296) (lf 88521357598865) (lf 88521357598865)) (node (lf 15772262603) (lf 6494001589552452780046) (lf 15772262603) (lf 15772262603)) (lf 17114783983) (lf 139654620971032))) (node (node (node (lf 11208417415) (lf 1144006674932367390) (lf 11208417415) (lf 11208417415)) (node (lf 96768366002312) (lf 122606553661476) (lf 96768366002312) (lf 96768366002312)) (node (lf 1777875) (lf 1062957275608023082) (lf 1777875) (lf 1777875)) (lf 3318163)) (node (node (lf 43431850270727) (lf 139653010489384) (lf 43431850270727) (lf 43431850270727)) (node (lf 105564995944592) (lf 129756533489712) (lf 105564995944592) (lf 105564995944592)) (lf 942183) (lf 139651668533324)) (node (node (lf 99516071190661) (lf 139653010587700) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114341559) (lf 134149546246152) (lf 17114341559) (lf 17114341559)) (lf 139654017663182) (lf 83565970948120)) (node (node (lf 319523) (lf 116009215262728) (lf 319523) (lf 319523)) (node (lf 130305886822541) (lf 134150351159316) (lf 130305886822541) (lf 130305886822541)) (lf 3522833) (lf 918826688060915740)))) (node (node (node (node (lf 1138821) (lf 819754091852234780) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855906) (lf 1004396184787566604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436465229) (lf 6272640672762163413028) (lf 5436465229) (lf 5436465229)) (lf 3162407)) (node (node (lf 110511187435657) (lf 7822320294045380313118) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 950352990869733412) (lf 26941055082509) (lf 26941055082509)) (lf 14564368585) (lf 98966985670684)) (node (node (lf 26939175854089) (lf 1144030865128063020) (lf 26939175854089) (lf 26939175854089)) (node (lf 3557072917) (lf 1071979320820219984) (lf 3557072917) (lf 3557072917)) (lf 6778560549) (lf 136349105750032)) (node (node (lf 1253401) (lf 1008922877246472250) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 738667308461096972) (lf 117111747289221) (lf 117111747289221)) (lf 134705544077493) (lf 1116985076765491224))) (node (node (node (lf 1409359877) (lf 123157785034780) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 950350790370050062) (lf 1384489) (lf 1384489)) (node (lf 123709085556881) (lf 1098976176619536420) (lf 123709085556881) (lf 123709085556881)) (lf 3211577)) (node (node (lf 10403045515) (lf 105564390932520) (lf 10403045515) (lf 10403045515)) (node (lf 1062944631225090188) (lf 116009617260582) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2056413) (lf 15033720878)) (node (node (lf 114908697059465) (lf 17047224366) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577388711) (lf 8781280757807751200776) (lf 16577388711) (lf 16577388711)) (lf 15503777959) (lf 136349105897488)) (node (node (lf 12550660251) (lf 139652205379668) (lf 12550660251) (lf 12550660251)) (node (lf 99135754527527676485877768) (lf 1062946278478315532) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905708437720) (lf 954868684320047128))) (node (node (node (lf 11074183301) (lf 136353266909212) (lf 11074183301) (lf 11074183301)) (node (lf 57728186064937) (lf 950350790772703252) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704738771093) (lf 936839987327336486) (lf 134704738771093) (lf 134704738771093)) (lf 3359055)) (node (node (lf 95117487743109) (lf 1144016571208253480) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189333009) (lf 129757338746922) (lf 26941189333009) (lf 26941189333009)) (lf 1843423) (lf 139651064479802)) (node (node (lf 12013707411) (lf 7527109350565335220276) (lf 12013707411) (lf 12013707411)) (node (lf 483381) (lf 1062942979674947592) (lf 483381) (lf 483381)) (lf 130307833233580) (lf 139650862809104)) (node (node (lf 123705863954577) (lf 1117009269511323724) (lf 123705863954577) (lf 123705863954577)) (node (lf 1679437) (lf 7674638246268285353998) (lf 1679437) (lf 1679437)) (lf 3252619) (lf 819741997224149020))) (node (node (node (lf 22541666230281) (lf 105563719843870) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 122606956314666) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777815) (lf 134156257673258) (lf 1777815) (lf 1777815)) (lf 3441009)) (node (node (lf 43433863667727) (lf 139649519829036) (lf 43433863667727) (lf 43433863667727)) (node (lf 92484965266054652776169490) (lf 134154580000816) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1990885) (lf 17047683267)) (node (node (lf 954846693886673028) (lf 1116994974383554614) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565600006302) (lf 6272532573176966791180) (lf 105565600006302) (lf 105565600006302)) (lf 7449944145) (lf 105563317043224)) (node (node (lf 1368227) (lf 950357387037261832) (lf 1368227) (lf 1368227)) (node (lf 8707800064226900869260) (lf 90170691354660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3375385) (lf 139649251344412)))) (node (node (node (node (lf 1138823) (lf 123157382332444) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 116007872430092) (lf 1368103) (lf 1368103)) (node (lf 5436465169) (lf 747687705076613156) (lf 5436465169) (lf 5436465169)) (lf 3424553)) (node (node (lf 7379382255801213173892) (lf 1008922875367424030) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 122606552809508) (lf 97318390292621) (lf 97318390292621)) (lf 16711950553) (lf 113262784528412)) (node (node (lf 44531361882121) (lf 136351521865774) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 130856849883240) (lf 134702322458773) (lf 134702322458773)) (lf 16443547845) (lf 1144001176434622480)) (node (node (lf 10330573028832560988168) (lf 139654621249594) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8412670170696942895236) (lf 8781388846397831544844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1103514964915290292) (lf 837753097467314200))) (node (node (node (lf 2483134469) (lf 15033958428) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 950356287928270862) (lf 57727112241189) (lf 57727112241189)) (node (lf 1008921229322190992) (lf 134151424901156) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244349)) (node (node (lf 7453250302387237781643) (lf 139649251393576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060971) (lf 129756533407782) (lf 61026184060971) (lf 61026184060971)) (lf 1826971) (lf 819754099167117364)) (node (node (lf 114908697043081) (lf 139651399090222) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772715033) (lf 7674512142180183867400) (lf 31339772715033) (lf 31339772715033)) (lf 7449960491) (lf 1116991673298485264)) (node (node (lf 1279038238836817932) (lf 7600977402648716738632) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7969930299079227113608) (lf 1062963870664622092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17114816755) (lf 7527172385566955733016))) (node (node (node (lf 1006706695) (lf 139652204494876) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824421) (lf 950357387842568212) (lf 97318121824421) (lf 97318121824421)) (node (lf 9003002018649834406036) (lf 936839988938145830) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3375445)) (node (node (lf 774698310208405636) (lf 139650863005736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288670225) (lf 950357389721616432) (lf 3288670225) (lf 3288670225)) (lf 123709890961617) (lf 116561320345684)) (node (node (lf 46731190542357) (lf 1144016572013559860) (lf 46731190542357) (lf 46731190542357)) (node (lf 434221) (lf 936823494652919816) (lf 434221) (lf 434221)) (lf 130307430383788) (lf 7600977371862391160848)) (node (node (lf 123708011454617) (lf 1144030867409764430) (lf 123708011454617) (lf 123708011454617)) (node (lf 1495239061920104460) (lf 1071986463216615438) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3293449) (lf 136350045290524))) (node (node (node (lf 79790579942186610048679940) (lf 1116991674238009374) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 837764100167843978) (lf 14966587448) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1827015) (lf 936845486496284720) (lf 1827015) (lf 1827015)) (lf 3187075)) (node (node (lf 113810124972175) (lf 7822257251347178405932) (lf 113810124972175) (lf 113810124972175)) (node (lf 100617462112403) (lf 116010422960178) (lf 100617462112403) (lf 100617462112403)) (lf 1990887) (lf 864774701002719248)) (node (node (lf 1237015) (lf 139650863120438) (lf 1237015) (lf 1237015)) (node (lf 139650460467358) (lf 8781289767206029213708) (lf 139650460467358) (lf 139650460467358)) (lf 860209) (lf 136349642620952)) (node (node (lf 88253503491431971867082756) (lf 122604674154504) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 61028197556295) (lf 91270203375654) (lf 61028197556295) (lf 61028197556295)) (lf 3391773) (lf 123156845395996)))) (node (node (node (node (lf 1204363) (lf 900819985864507420) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 129756533194764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416017) (lf 7674611236765148987428) (lf 5436416017) (lf 5436416017)) (lf 3457327)) (node (node (lf 1138699) (lf 139653010407454) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 129756533391396) (lf 130303739125901) (lf 130303739125901)) (lf 16711884953) (lf 810737553727979550)) (node (node (lf 10035389090457605750792) (lf 139650190983214) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134152566636692) (lf 130857723224174) (lf 134152566636692) (lf 134152566636692)) (lf 1892455) (lf 1008898685171728400)) (node (node (lf 972861642219094152) (lf 123158994092108) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503843527) (lf 6494019602851450667020) (lf 15503843527) (lf 15503843527)) (lf 16712130791) (lf 864790094702608408))) (node (node (node (lf 4630814725) (lf 123158724673564) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 122605076414478) (lf 31338833174537) (lf 31338833174537)) (node (lf 1745107) (lf 1071986464693010468) (lf 1745107) (lf 1745107)) (lf 3195205)) (node (node (lf 42334217707533) (lf 864791195287994408) (lf 42334217707533) (lf 42334217707533)) (node (lf 25841409253391) (lf 1004399485335765034) (lf 25841409253391) (lf 25841409253391)) (lf 2056395) (lf 123157383241780)) (node (node (lf 97317584773257) (lf 139651801792558) (lf 97317584773257) (lf 97317584773257)) (node (lf 1405154423310975000) (lf 936836692550746120) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 15906726059) (lf 864793392700669968)) (node (node (lf 1288081172555055118) (lf 1008922878185996360) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 972891882211803272) (lf 720657313769357326) (lf 972891882211803272) (lf 972891882211803272)) (lf 16846250171) (lf 1008922874964770840))) (node (node (node (lf 10134560903) (lf 756691601904173086) (lf 10134560903) (lf 10134560903)) (node (lf 792726454291169416) (lf 129756533260308) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 680007) (lf 7674638261661448142890) (lf 680007) (lf 680007)) (lf 3539285)) (node (node (lf 918828891447050372) (lf 1117004869048827944) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751766673) (lf 950367285326413872) (lf 106114751766673) (lf 106114751766673)) (lf 8302034753247350751392) (lf 17047224483)) (node (node (lf 83418980840616371454885892) (lf 1117002670830846004) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953542839) (lf 1062963870396186632) (lf 12953542839) (lf 12953542839)) (lf 140203773452495) (lf 139654620905488)) (node (node (lf 1008911880453079192) (lf 139654621462612) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 130305886871693) (lf 8781388850795878055956) (lf 130305886871693) (lf 130305886871693)) (lf 3162383) (lf 819747494782369820))) (node (node (node (lf 110510650499207) (lf 7822257243650597011486) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944578863022218) (lf 14966587496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1630359) (lf 936846584397103154) (lf 1630359) (lf 1630359)) (lf 107212047613968)) (node (node (lf 927820697673220230) (lf 136352328155180) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8929061901273685835922) (lf 14966128696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1925315) (lf 810727101253779472)) (node (node (lf 10268893331) (lf 918839889582719034) (lf 10268893331) (lf 10268893331)) (node (lf 1614019) (lf 666609717644263436) (lf 1614019) (lf 1614019)) (lf 16846332147) (lf 7379409281792660979736)) (node (node (lf 99517413531813) (lf 1004380791624548364) (lf 99517413531813) (lf 99517413531813)) (node (lf 100949364644900102929432590) (lf 134151828406314) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3408159) (lf 100059182383132))))) (node (node (node (node (node (lf 155659) (lf 15032762396) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 950350790235832332) (lf 99517413499013) (lf 99517413499013)) (node (lf 8781650092016033906830) (lf 129755526725700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3227941)) (node (node (lf 92919001325701) (lf 123158188507166) (lf 92919001325701) (lf 92919001325701)) (node (lf 24741897609229) (lf 16376291488) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973385241) (lf 1071986467645800528) (lf 5973385241) (lf 5973385241)) (lf 107215269855256)) (node (node (lf 9346855575561) (lf 1144026467081486380) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639461) (lf 16376389688) (lf 3825639461) (lf 3825639461)) (lf 8929278100447367282850) (lf 927820693310242832)) (node (node (lf 12282224791) (lf 1008916280176607290) (lf 12282224791) (lf 12282224791)) (node (lf 97926681079912863791333380) (lf 6125057699778824273932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905641205973) (lf 7379454317788934766616))) (node (node (node (lf 7158066364012550996100) (lf 105565598990364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 122606285078542) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 123709085573265) (lf 7674638258362913259556) (lf 123709085573265) (lf 123709085573265)) (lf 3309875)) (node (node (lf 10403029131) (lf 810740295393460264) (lf 10403029131) (lf 10403029131)) (node (lf 792728653582860428) (lf 1004396186532397094) (lf 792728653582860428) (lf 792728653582860428)) (lf 1827037) (lf 107214866432046)) (node (node (lf 114908697059469) (lf 113262583201838) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282388647) (lf 6051162634893771505672) (lf 12282388647) (lf 12282388647)) (lf 16040911047) (lf 1144008873016131600)) (node (node (lf 3959676955) (lf 139651802726478) (lf 3959676955) (lf 3959676955)) (node (lf 57729259970569) (lf 8781415867995595816972) (lf 57729259970569) (lf 57729259970569)) (lf 9372063017957968363702) (lf 1008908581313396760))) (node (node (node (lf 10000375941) (lf 136353132675100) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 1071979316391034894) (lf 31338833158153) (lf 31338833158153)) (node (lf 1531272257522516036) (lf 792724800862027814) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3375437)) (node (node (lf 95117487743115) (lf 7822257249148155150376) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328842871013425166) (lf 950373881993625642) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 14832804045) (lf 927848738104918074)) (node (node (lf 3422724115) (lf 17047683118) (lf 3422724115) (lf 3422724115)) (node (lf 12550758555) (lf 7674593206973476683784) (lf 12550758555) (lf 12550758555)) (lf 130307900154029) (lf 927847086018904080)) (node (node (lf 106113677910169) (lf 7822347340931912024140) (lf 106113677910169) (lf 106113677910169)) (node (lf 15772278987) (lf 1062940781054312462) (lf 15772278987) (lf 15772278987)) (lf 1148555360443678942) (lf 756691601501437980))) (node (node (node (lf 13356032135) (lf 6862963501421172195358) (lf 13356032135) (lf 13356032135)) (node (lf 96768365985928) (lf 116009618112550) (lf 96768365985928) (lf 96768365985928)) (node (lf 1827033) (lf 1062963872677888042) (lf 1827033) (lf 1827033)) (lf 3211625)) (node (node (lf 25840603766799) (lf 139654621102120) (lf 25840603766799) (lf 25840603766799)) (node (lf 105564995911824) (lf 129757338796080) (lf 105564995911824) (lf 105564995911824)) (lf 942187) (lf 139651802751054)) (node (node (lf 117110136316053) (lf 139654621200436) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114341535) (lf 1071986462813962248) (lf 17114341535) (lf 17114341535)) (lf 139654017630414) (lf 810731499300290584)) (node (node (lf 352291) (lf 122606285029384) (lf 352291) (lf 352291)) (node (lf 130306960629901) (lf 747687708834709540) (lf 130306960629901) (lf 130306960629901)) (lf 3178773) (lf 927833887449874460)))) (node (node (node (node (lf 1204357) (lf 837768490630152220) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 950356287794053132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523155985) (lf 6494001601647080685604) (lf 44535523155985) (lf 44535523155985)) (lf 3211559)) (node (node (lf 110512261177481) (lf 7822338308443889827870) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288702989) (lf 1004396186398179364) (lf 3288702989) (lf 3288702989)) (lf 16711885013) (lf 12886237212)) (node (node (lf 44531361898505) (lf 139653010522156) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 134154580262992) (lf 99517816152213) (lf 99517816152213)) (lf 16443613413) (lf 139647640633360)) (node (node (lf 31337759285257) (lf 1144030866067587130) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670172896167502018) (lf 7674584201973245181964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1117027414004498644) (lf 1144006674529714200))) (node (node (node (lf 2483101701) (lf 136351924568092) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 1004393985898496014) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085524113) (lf 936838887815708708) (lf 123709085524113) (lf 123709085524113)) (lf 3277113)) (node (node (lf 11476787339) (lf 900812289283047464) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693858444) (lf 1004417077253636134) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1810587) (lf 15033983022)) (node (node (lf 97317584773263) (lf 954873077803057198) (lf 97317584773263) (lf 97317584773263)) (node (lf 1107986125593821334) (lf 6493893499862860808200) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1108016365720617126) (lf 139647640780816)) (node (node (lf 12550627467) (lf 16644833472) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485861384) (lf 1098975075497279500) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905708437720) (lf 123158188458008))) (node (node (node (lf 13221666949) (lf 139651801792540) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 950352989795991572) (lf 57727649128457) (lf 57727649128457)) (node (lf 134704470204565) (lf 91266444886054) (lf 134704470204565) (lf 134704470204565)) (lf 3440975)) (node (node (lf 112709673787525) (lf 927847087629516840) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719401) (lf 1071972721200316458) (lf 3288719401) (lf 3288719401)) (lf 1827023) (lf 109964250579016)) (node (node (lf 7748434236364146507923) (lf 7600896326860307644468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959791645) (lf 8781415865796572561416) (lf 3959791645) (lf 3959791645)) (lf 1067481769849749676) (lf 7527172381168909221904)) (node (node (lf 123708011454623) (lf 1144030867275546700) (lf 123708011454623) (lf 123708011454623)) (node (lf 42336231399437) (lf 1062946278612533262) (lf 42336231399437) (lf 42336231399437)) (lf 3285391) (lf 837756396002066460))) (node (node (node (lf 40133852274697) (lf 136350045421598) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 116010289201200) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728711) (lf 801737494453698608) (lf 1728711) (lf 1728711)) (lf 3482023)) (node (node (lf 81604190059559036492267526) (lf 1144013272941756460) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 92487031319406406334308386) (lf 134155385307184) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1876163) (lf 684626310076760080)) (node (node (lf 954862087250813074) (lf 1144016572147777590) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 139650863153334) (lf 6493893502061884063756) (lf 139650863153334) (lf 139650863153334)) (lf 7449944113) (lf 918817891967795224)) (node (node (lf 1400995) (lf 116007603994632) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898132620) (lf 90170691747876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3408153) (lf 94561087356956)))) (node (node (node (node (lf 1204359) (lf 136351521865756) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 122604942196748) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436448841) (lf 1062940782530707492) (lf 5436448841) (lf 5436448841)) (lf 3162411)) (node (node (lf 7379454313395251101828) (lf 1117009266424315934) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304007577771) (lf 1004417077119418404) (lf 130304007577771) (lf 130304007577771)) (lf 15101272217) (lf 15033983004)) (node (node (lf 44533509398541) (lf 139650056749102) (lf 44533509398541) (lf 44533509398541)) (node (lf 99517749035156) (lf 16376291432) (lf 99517749035156) (lf 99517749035156)) (lf 16443547813) (lf 756683905322778640)) (node (node (lf 88520954912905) (lf 136352865189960) (lf 88520954912905) (lf 88520954912905)) (node (lf 8412670172895966150788) (lf 747674507715854348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023543) (lf 900803493190025240))) (node (node (node (lf 4630618117) (lf 16644571164) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061863) (lf 1004399483456716814) (lf 31339370061863) (lf 31339370061863)) (node (lf 1008921229322158224) (lf 1062963872275234852) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3277117)) (node (node (lf 1155085) (lf 1116991674909098024) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 129757338714150) (lf 26941189316623) (lf 26941189316623)) (lf 1728715) (lf 837768497676632116)) (node (node (lf 97317584773261) (lf 954875276826345518) (lf 97317584773261) (lf 97317584773261)) (node (lf 11511025036863824265240) (lf 747685508200841224) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 16040960235) (lf 1144013271062708240)) (node (node (lf 1302559) (lf 7822338331533634011208) (lf 1302559) (lf 1302559)) (node (lf 936859236700815496) (lf 129751768170508) (lf 936859236700815496) (lf 936859236700815496)) (lf 17114816747) (lf 1144024266716020760))) (node (node (node (lf 2617319431) (lf 16644833308) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 116008409301012) (lf 92919941079177) (lf 92919941079177)) (node (lf 9002984002601856041108) (lf 8781587019075087368230) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3391829)) (node (node (lf 918813498284261508) (lf 1117002670025539624) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 1004400585250062384) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 123709890896033) (lf 15033958563)) (node (node (lf 46732801155093) (lf 918839889180065844) (lf 46732801155093) (lf 46732801155093)) (node (lf 434205) (lf 129751499341832) (lf 434205) (lf 434205)) (lf 1957999) (lf 1117005966949859344)) (node (node (lf 123708011454609) (lf 139653010800718) (lf 123708011454609) (lf 123708011454609)) (node (lf 1495239061920055308) (lf 765699907515662356) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3178765) (lf 139648580173852))) (node (node (node (lf 79791760605864921497911300) (lf 1144013272002232350) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944578930204834) (lf 116011631378500) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 2023647) (lf 129754184089648) (lf 2023647) (lf 2023647)) (lf 3219847)) (node (node (lf 113810124955787) (lf 1008908582655574060) (lf 113810124955787) (lf 113810124955787)) (node (lf 6863008549520194945170) (lf 129756533506098) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1892547) (lf 1143997877899690000)) (node (node (lf 2080579607) (lf 1144030865799151670) (lf 2080579607) (lf 2080579607)) (node (lf 12953460897) (lf 6124985642184786214924) (lf 12953460897) (lf 12953460897)) (lf 7047094321) (lf 139648177504280)) (node (node (lf 88255274414894044227608610) (lf 129756533161992) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100949364644900102929465414) (lf 129753513459750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3440925) (lf 136350984929308)))) (node (node (node (node (lf 1335435) (lf 918834384642424860) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 129757338501132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858317001) (lf 765702103586127908) (lf 114912858317001) (lf 114912858317001)) (lf 3211569)) (node (node (lf 1006739467) (lf 139654621020190) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 129757338697764) (lf 97318390243469) (lf 97318390243469)) (lf 680011) (lf 878304192522305566)) (node (node (lf 10035389090457605734408) (lf 954865381221548078) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1499191) (lf 16376496339) (lf 1499191) (lf 1499191)) (lf 7047274535) (lf 1116985076228620304)) (node (node (lf 972865490711134344) (lf 136353133625420) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13893165191) (lf 765688906225369100) (lf 13893165191) (lf 13893165191)) (lf 16712130743) (lf 1116991673835356184))) (node (node (node (lf 9463472261) (lf 136352864206876) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 116008007041038) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728707) (lf 134156257624100) (lf 1728707) (lf 1728707)) (lf 3227973)) (node (node (lf 42334217805837) (lf 1116992774420742184) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049810471) (lf 950357389318963242) (lf 61026049810471) (lf 61026049810471)) (lf 1663131) (lf 136351522775092)) (node (node (lf 114909770817673) (lf 123159530078254) (lf 114909770817673) (lf 114909770817673)) (node (lf 1531963) (lf 129753110609928) (lf 1531963) (lf 1531963)) (lf 16040943787) (lf 7822257235954015617040)) (node (node (lf 1288081172555022350) (lf 1117009269242888264) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1663051) (lf 129753110659086) (lf 1663051) (lf 1663051)) (lf 1144052310303654074) (lf 1117009266021662744))) (node (node (node (lf 11208302727) (lf 6862945487022662680606) (lf 11208302727) (lf 11208302727)) (node (lf 96768366002340) (lf 1071972719723921428) (lf 96768366002340) (lf 96768366002340)) (node (lf 778311) (lf 792726999885283370) (lf 778311) (lf 778311)) (lf 3424599)) (node (node (lf 918828891648401540) (lf 1144026466813050920) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751733905) (lf 1004410480854859824) (lf 106114751733905) (lf 106114751733905)) (lf 1013431976714764448) (lf 17047249088)) (node (node (lf 99516071190675) (lf 1117004869854134324) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953542815) (lf 8781587002582412951560) (lf 12953542815) (lf 12953542815)) (lf 1144045712696983758) (lf 711652306021744664)) (node (node (lf 1008911880453079184) (lf 17047683296) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 130306155323589) (lf 1098968478964285460) (lf 130306155323589) (lf 130306155323589)) (lf 3375377) (lf 837761893560287260))) (node (node (node (lf 92919001325703) (lf 1008908581716049950) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417261) (lf 15839420576) (lf 1417261) (lf 1417261)) (node (lf 2023575) (lf 134152364425266) (lf 2023575) (lf 2023575)) (lf 810737552788455440)) (node (node (lf 927828394321764490) (lf 139650863038508) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1482805) (lf 15839420472) (lf 1482805) (lf 1482805)) (lf 1925283) (lf 819734300642738192)) (node (node (lf 10671562903) (lf 927847088837476410) (lf 10671562903) (lf 10671562903)) (node (lf 1630403) (lf 738678309214519308) (lf 1630403) (lf 1630403)) (lf 16443662515) (lf 1144001176971493400)) (node (node (lf 95119098552453) (lf 950340894631034892) (lf 95119098552453) (lf 95119098552453)) (node (lf 131405666967695) (lf 129754184548400) (lf 131405666967695) (lf 131405666967695)) (lf 3440927) (lf 102258474074140))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16643375132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1004393985764278284) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 129756332032080) (lf 1712209) (lf 1712209)) (lf 3260709)) (node (node (lf 110512261111941) (lf 136352328040478) (lf 110512261111941) (lf 110512261111941)) (node (lf 3020251149) (lf 950350791846445092) (lf 3020251149) (lf 3020251149)) (node (lf 5973286937) (lf 130857722298472) (lf 5973286937) (lf 5973286937)) (lf 139651064201240)) (node (node (lf 26939175854093) (lf 1117005968828907564) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639445) (lf 116011630919748) (lf 3825639445) (lf 3825639445)) (lf 7047258181) (lf 954842291477118992)) (node (node (lf 12282159239) (lf 7822338323837052616762) (lf 12282159239) (lf 12282159239)) (node (lf 117111747322053) (lf 6272631652368769122316) (lf 117111747322053) (lf 117111747322053)) (lf 136905641205941) (lf 7527028270378879615000))) (node (node (node (lf 1089541) (lf 900822184887795740) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 950349690858405902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123709085556937) (lf 792723701350400036) (lf 123709085556937) (lf 123709085556937)) (lf 3424567)) (node (node (lf 11476770955) (lf 819747494782418984) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280693907620) (lf 950356289538883622) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1810643) (lf 116559171977262)) (node (node (lf 88520417992841) (lf 15033958446) (lf 88520417992841) (lf 88520417992841)) (node (lf 16577388723) (lf 6493884492663606050824) (lf 16577388723) (lf 16577388723)) (lf 16040911015) (lf 105562780319760)) (node (node (lf 10671579283) (lf 123159530963028) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874249) (lf 1098971776962347020) (lf 57729796874249) (lf 57729796874249)) (lf 136905708437720) (lf 1116994972370288664))) (node (node (node (lf 11074117765) (lf 139651667558428) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 116009215361044) (lf 57728185999397) (lf 57728185999397)) (node (lf 12544182333624451366932) (lf 1062946280223146022) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3391821)) (node (node (lf 112709673787531) (lf 1008908582387138600) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450033) (lf 116009886089258) (lf 1450033) (lf 1450033)) (lf 778319) (lf 123158390063162)) (node (node (lf 10134659219) (lf 864793395116589108) (lf 10134659219) (lf 10134659219)) (node (lf 16845856939) (lf 1062940780651659272) (lf 16845856939) (lf 16845856939)) (lf 130307497500845) (lf 954868683783176208)) (node (node (lf 123705863954585) (lf 1008919579919499340) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893197963) (lf 6494019603950962294798) (lf 13893197963) (lf 13893197963)) (lf 3187075) (lf 86864505847836))) (node (node (node (lf 7305658333200028598407) (lf 1116987276191432734) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 122606687879206) (lf 1400875) (lf 1400875)) (node (lf 1777863) (lf 129753781436458) (lf 1777863) (lf 1777863)) (lf 3309929)) (node (node (lf 43432789811215) (lf 837764092583591980) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 1071972721602969648) (lf 1466419) (lf 1466419)) (lf 1892581) (lf 139652205404244)) (node (node (lf 117110136283269) (lf 864793395250806838) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114292407) (lf 134156257394696) (lf 17114292407) (lf 17114292407)) (lf 1144045712696983758) (lf 819738698689249304)) (node (node (lf 417827) (lf 950352988990685192) (lf 417827) (lf 417827)) (node (lf 8707854109071898132676) (lf 765702107344224292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195157) (lf 123156576927772)))) (node (node (node (node (lf 1335429) (lf 105565196288028) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1004399483322499084) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465225) (lf 747687701855387684) (lf 5436465225) (lf 5436465225)) (lf 3227943)) (node (node (lf 110512261243017) (lf 1117005967889383454) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020201997) (lf 1004399484933111844) (lf 3020201997) (lf 3020201997)) (lf 14564368537) (lf 13087801372)) (node (node (lf 44533509398543) (lf 139654621134892) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573477) (lf 15839420520) (lf 134702322573477) (lf 134702322573477)) (lf 15906676933) (lf 864777999537651728)) (node (node (lf 10330573011789929414664) (lf 136354475753530) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7822338331541218279556) (lf 738667311682322444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1117027414004498612) (lf 6862963498122637312024))) (node (node (node (lf 4630585349) (lf 139650459451420) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 950352989393338382) (lf 31338833174565) (lf 31338833174565)) (node (lf 1008921229322191048) (lf 90166933258276) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3309881)) (node (node (lf 11476885643) (lf 927833887449923624) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 116009617653798) (lf 26941189349415) (lf 26941189349415)) (lf 1827019) (lf 17046986798)) (node (node (lf 88520417976457) (lf 123158724673582) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772813353) (lf 7674485120582419595272) (lf 31339772813353) (lf 31339772813353)) (lf 7047028777) (lf 6862999522521609830416)) (node (node (lf 837756402512576650) (lf 17047486656) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 114912455598217) (lf 76972793724940) (lf 114912455598217) (lf 114912455598217)) (lf 16712122584) (lf 136352327991320))) (node (node (node (lf 13221798021) (lf 123159530078236) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 950356288330924052) (lf 57728185999369) (lf 57728185999369)) (node (lf 9003002018649834406084) (lf 129753512607782) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3457359)) (node (node (lf 112711552868493) (lf 123158188589096) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719377) (lf 1071979318270083114) (lf 3288719377) (lf 3288719377)) (lf 2089183) (lf 112163273834572)) (node (node (lf 1220629) (lf 1008908583192444980) (lf 1220629) (lf 1220629)) (node (lf 483373) (lf 7674638242969750470664) (lf 483373) (lf 483373)) (lf 130307833036972) (lf 7600959357463881646096)) (node (node (lf 106113677861009) (lf 139653010784332) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535388872717) (lf 8781532962685419290638) (lf 44535388872717) (lf 44535388872717)) (lf 3318163) (lf 954849988058529820))) (node (node (node (lf 40134926016521) (lf 139648580304926) (lf 40134926016521) (lf 40134926016521)) (node (lf 102815948431499) (lf 122607358967856) (lf 102815948431499) (lf 102815948431499)) (node (lf 2023635) (lf 936845484885475376) (lf 2023635) (lf 2023635)) (lf 3252619)) (node (node (lf 81605370723237347941498886) (lf 6863008545114027376684) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 92487031301390908245950482) (lf 116010422566962) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1876131) (lf 6198790635077291409424)) (node (node (lf 954862087049461892) (lf 123158188703798) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139650863153310) (lf 7674485122781442850828) (lf 139650863153310) (lf 139650863153310)) (lf 909361) (lf 954846689523630104)) (node (node (lf 1466531) (lf 122604673761288) (lf 1466531) (lf 1466531)) (node (lf 8707854107422429315212) (lf 129753379242020) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3424537) (lf 819749693805658140)))) (node (node (node (node (lf 1335431) (lf 139650056749084) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 116007872823308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388905489) (lf 6494019616045590200356) (lf 44535388905489) (lf 44535388905489)) (lf 3195179)) (node (node (lf 7379454317793767399558) (lf 1144030864188538910) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 95119232770189) (lf 116009483436068) (lf 95119232770189) (lf 95119232770189)) (lf 16711885001) (lf 16644595740)) (node (node (lf 44533509398537) (lf 837769590141796398) (lf 44533509398537) (lf 44533509398537)) (node (lf 134152566751396) (lf 16376389736) (lf 134152566751396) (lf 134152566751396)) (lf 15369543845) (lf 6862945479326081286160)) (node (node (lf 720660063086346376) (lf 139651400073288) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5302198343) (lf 747674510937079820) (lf 5302198343) (lf 5302198343)) (lf 16712130803) (lf 139648177651736))) (node (node (node (lf 2483200005) (lf 17047224348) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 950357387439915022) (lf 26940786663433) (lf 26940786663433)) (node (lf 1008921229187940496) (lf 8781587017975575740452) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3309885)) (node (node (lf 24740957921293) (lf 1144013272673321000) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060967) (lf 1071979318001647654) (lf 61026184060967) (lf 61026184060967)) (lf 2056403) (lf 105565197197364)) (node (node (lf 114909770817677) (lf 139651667558446) (lf 114909770817677) (lf 114909770817677)) (node (lf 1405154423445291048) (lf 765699906710355976) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 16846266603) (lf 1116992772810129424)) (node (node (lf 10551960965571011592206) (lf 1008918480139419720) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 972888033719779464) (lf 1071986463082397708) (lf 972888033719779464) (lf 972888033719779464)) (lf 17114816699) (lf 7822338305145354944536))) (node (node (node (lf 2617368583) (lf 17047486492) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824393) (lf 122605479067668) (lf 97318121824393) (lf 97318121824393)) (node (lf 974937) (lf 129753513000998) (lf 974937) (lf 974937)) (lf 3424597)) (node (node (lf 7527046280383705464964) (lf 1144024267789762600) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766697) (lf 116010288349232) (lf 106114751766697) (lf 106114751766697)) (lf 123709622460577) (lf 15033983168)) (node (node (lf 46732801187861) (lf 123158188687412) (lf 46732801187861) (lf 46732801187861)) (node (lf 368669) (lf 8781532959386884407304) (lf 368669) (lf 368669)) (lf 7449731119) (lf 1144030863249014800)) (node (node (lf 864779649745617040) (lf 136354475966548) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114912724082885) (lf 129753110708244) (lf 114912724082885) (lf 114912724082885)) (lf 3244301) (lf 774711497837576220))) (node (node (node (lf 79791760605869319544422404) (lf 1144014371513876510) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053936882281627786) (lf 122609506451536) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1826967) (lf 1071986465498316848) (lf 1826967) (lf 1826967)) (lf 3416479)) (node (node (lf 711647915559436422) (lf 1116994973712465964) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 116011630624824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1892515) (lf 756683904920027152)) (node (node (lf 3691192343) (lf 139653010604086) (lf 3691192343) (lf 3691192343)) (node (lf 12953452704) (lf 7231790286609372577804) (lf 12953452704) (lf 12953452704)) (lf 1657385142991847472) (lf 6198817661073102192664)) (node (node (lf 88255274378863047984037892) (lf 129757338468360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100948774286038799349235726) (lf 93469226237994) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3522845) (lf 139649519812636)))) (node (node (node (node (lf 1597579) (lf 123157516566556) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 1071979316256817164) (lf 100616656707719) (lf 100616656707719)) (node (lf 123709085573325) (lf 1062942981553995812) (lf 123709085573325) (lf 123709085573325)) (lf 3244337)) (node (node (lf 2885787659) (lf 6862963506918730334248) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 1071972720797663268) (lf 130304007577765) (lf 130304007577765)) (lf 679963) (lf 107215269904414)) (node (node (lf 79724190736521) (lf 123157785034798) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 16376496351) (lf 31339772796967) (lf 31339772796967)) (lf 7449927719) (lf 1144006673992843280)) (node (node (lf 972865490711117960) (lf 139651668508748) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8486430125394151096454) (lf 7674611223571009454092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114783987) (lf 6863008534118911098904))) (node (node (node (lf 10000343173) (lf 139651399090204) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 122605076807694) (lf 57727112241161) (lf 57727112241161)) (node (lf 1990867) (lf 1062942981688213542) (lf 1990867) (lf 1990867)) (lf 3375433)) (node (node (lf 80999653353768227677749252) (lf 1144014372184965160) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049810447) (lf 116009885696042) (lf 61026049810447) (lf 61026049810447)) (lf 9224371956932425629850) (lf 107215270101046)) (node (node (lf 114910844559497) (lf 136353669611566) (lf 114910844559497) (lf 114910844559497)) (node (lf 3959840811) (lf 6272631650169745866760) (lf 3959840811) (lf 3959840811)) (lf 16846250155) (lf 1008908580776525840)) (node (node (lf 10805829775) (lf 1144030867007111240) (lf 10805829775) (lf 10805829775)) (node (lf 5302231115) (lf 6272631653468280750094) (lf 5302231115) (lf 5302231115)) (lf 17114816759) (lf 1144030863785885720))) (node (node (node (lf 13355786375) (lf 7379454321087469649950) (lf 13355786375) (lf 13355786375)) (node (lf 792726454291169416) (lf 134154579771412) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 581655) (lf 1062946280491581482) (lf 581655) (lf 581655)) (lf 3359067)) (node (node (lf 1171471) (lf 1008919577503580200) (lf 1171471) (lf 1171471)) (node (lf 105564995944616) (lf 1004417077924724784) (lf 105564995944616) (lf 105564995944616)) (lf 1013431976714698912) (lf 139651400097864)) (node (node (lf 117108257235091) (lf 1144026467618357300) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114341563) (lf 1098992667415150600) (lf 17114341563) (lf 17114341563)) (lf 139654017663206) (lf 756688302966538264)) (node (node (lf 1008911880453030032) (lf 1004379691844468744) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114912724033677) (lf 6567833605142233874452) (lf 114912724033677) (lf 114912724033677)) (lf 3440913) (lf 105564390883356))) (node (node (node (lf 110511187370119) (lf 1116994972772941854) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703019) (lf 15839002719) (lf 3288703019) (lf 3288703019)) (node (lf 9076798002143725928598) (lf 114356189265976) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 107215269789712)) (node (node (lf 927828394321764486) (lf 1117002670293975084) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825639475) (lf 15839518776) (lf 3825639475) (lf 3825639475)) (lf 1990851) (lf 837748699420655632)) (node (node (lf 10268893319) (lf 954868686601748538) (lf 10268893319) (lf 10268893319)) (node (lf 1663171) (lf 765699906978791436) (lf 1663171) (lf 1663171)) (lf 16577880243) (lf 756688303369289752)) (node (node (lf 125905692598437) (lf 116009215295500) (lf 125905692598437) (lf 125905692598437)) (node (lf 8781650092566125297862) (lf 10738270264) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3473695) (lf 12885278748))))))
set_option maxRecDepth 524288 in
private def p18733 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ec22a43c986fe0f221c7c37b071d0e461bd83908803133420044e1899613821cfc37d073d09ee0f6827a84eb07b413a427783da09da201c4cd08050ffe26683fe880b133420245c5899e171217dc1ef05f50bde0f782f6991707bc6454d498302067a0e0c4d10381350e2488d428ea707b43a945d98522176264bc491192d351e0db84a107ed35161e083ec9a0700f4048415f833206740af8d1299fb13446814655890a06840ba84c902a610e42248cfd0ca9350e26584c3084e136a47ec8fd1a8316642d74cf599ea191a69fc181033534f60e381989a770f04321c4c3083e0f9a0dcc4c902ea06e231cc6710c8517de31c85f68c4719bc3114d398b3a16ba69bc383075903360668024888f10e42234d3582a633ca699c907084623fa698c6430ce2177a697c3970755177632585dc9a5b126c2d54d2b83d20c5a694c5990b55348e18b8d2306310c862fe86270641349e39280b91209349621c814f0891348e025820c991f132464745e38c72178a325c6790c9532ee0f68cba9a1f132c0e38d0e88b3116422b8320870f10ec1c34d218172103408c4ce58876339268fc46b08fa16aa0c8c485032103c60be84d1038607040ce819901e20574689461b8cda186a0b0c16702c2009268ec0b90365346e0a9817519e5346624781989a2f132c6874d1581163282689c08300f20092688c43907061112687c49509b9193e336864e9a1b01b40c9419182a60642685c2f1063134262ce85aa999310ec6644d07898610ac26d46278ce2189a2f7c6710bdd33e62cd85970a09228e2da85b30a09114e00d80da889f10ec2294387870e113a450c43b089d0bd60a582f48bdb17cc2f645eb8bd6064204cc17519f1025e04b80090131227e2c185870a091f5e45187d711420d7c1a8889e9a0b126c0cc4cff899633fa681c1a901e20702679c485087233ca680c105036533fe24684c109b933f633b85fb037133ee1cc83b899f313240d281b899ef02e45c14cf58cee190232bc6710cad33ce224819119e3195433b85ec99df06040cc4ced81ce046a2f9c6770be5154e265855299d71664674c58919cf12342d541f7807607da672c4c5070e1142671c52b0a5211fa670c53d0abd337e05380d299bb09f42a54cdb8a1a152a66cc12301a52d265a486029983330415240af815e12fa66bc53b04e90376053827281b3036400580dc99ab13c42a54cd38936066a1f8c5270a7a0fc41144cb589d632d2668c5130b1d333e29982bf014209aa31ac6690c6933360f0850903ea0cde19b86030cea18aa665c31d066d33262608452998f125c2d64cc5815a09da661c00901ed33061ed83e5097d32fe0a58ca3808a05a213cc29304f12d6604e8107017d16c60268ca28b5316a423485b0969f14d42a545d58baa2d645a74cbd89f2157a65dc53b04ed32e608382d496b315cc5ac4cb38a22152a5afc53f097d0e561bd83e307291886339862096b70dec1ca4b5380ca11fa5a8c06104492d2633a861c85f307a417c460b8ce6182a307c1e9009e145c10745cb8b96183a5a2c549165314dc29c84be8bcb07a428a857d0422003417b45d596a6179459983070ba9185e30685e98cea185a2eac5d503d217a412985d9169232cc106800904420c945a8833f0baa17a42ec8b4904a607a4659820d001208942938b5d0a6608841928b51008e2ca404f831d168a17945998b2f0c46172c143861904d9176612981e916b6083427384e90bb12d161298b450baa07a40f281e716922d445ad820d09ce13a411182f104e92d6e004800b044a13c413b4b458baa07a4659820a965f051417546318362027c143835904d2185431845e996b62d7c28a85d503d217a44748b49050e2ca4023820d04562d7c28a8b4503c6179459985d516a607a41438b29008e08441878b51028a0c7c19f82eb13670cdc31086730c5117a62ea8b5f0a2a17a45a488e98a76152a2f4c9b3168a17542f48b2f057623a265bc37b009e145c1c84cb589f2152a59dc37b009e145c1c945cd8b9a18b419b45e9996a2cea2e7c5cf0bd118563398614996b04b417145e58baa07a40258b5b0a2208441898b5e8bb308941f8c01304ed0fae1f884a907d5175614f8b5a8b8f198c2ec415b806206c41bd809f03ca0cfc0a2826d0c2a171c2ea85e50186056c1e58443072918f62eb866f0c7932ce2888b5a996307a40278517041926ce1ba8b3a8c0b19bc30247538a8202c413c42f98a2a15f417c800d0421154e260848909b5153e2a784e90aa51d3e2ee85f98cf217e207fc4bd07d103f607e801301fd1d363a7841b082a1d323a7c7530e9a102c3a747538832104c4d9474d8ea6103c3a64caf80aa147410d4cad815a14ec13d4cab8a4e14d42b34ca9899610ec244847e994f132c24984dc95bb132c20f83c108012b6e053829301a515fe56e8adb08fd0c9e2bf81ef064e0bec1a083430165329626783708b730d241ddc5bb0b7214121dac3bb08ce0ed2651c37b089a144c1ca44998932066a650c4990339327e33b8654993b111c0d98c9b8cae19c42fa43c7878e101264cc3990996108c2004c978996109c26184d88acb14f413d45638aca13c42b14c95832617ae2fc86790bd5067e24d819c832f067c235819699270b74106800b04ed324626481a1191f05e40dc4c8d814a02a425f4c8b82960bda644c04501a9) (ReplayFast.packedGroup 6 0x14d42a44c9b8892326c68e444589061112055c149015600926f4c27504f6029c1564de7852e011c06d4de5801e00740694cc39986035262ecc5d04fe0a2460e4c5d984e0a0c62e4b8d850e0a0c5c64b9f973e0a3c60d4de38636052c17d4de19bc20a1c1478c1e9bc32e8c1418b909bbf048c09c84009bbb002c00d816a9bb7002400a816a9bb30f842194dd7832a02426eac0411ba71444106411d817204726e8c41f09b1373e28a820a96ff2dfc1418b7c9b9b011c1044dcb8a7a09d26e4c2590411371e288820a9b8301140b74da1809235d605180d4893b17fc32785fd0992039c1cb8461093a0fda6b8cd750bf534ce286858e9a4f122426088a1089e01340b44ce599c608a2245c48b19c9342620c80b917513406022804908a123be02388ee87fb0ff42194cf3877e0fe247ec415077e23f2630c4c318c117ae0a98485034217aa5d6c179072e2eb265dc491085a1382630c42b09bd1c860aa8720982f0f2425f4bad81d62e6e6e081b6888b0e0c22245eb82f217ac6474b8997120a24141828f17352e265d68b89050e305a5d6c27f051a2e1a5adcbad050e3182481c04b11ff145410848f387a623ec22448ef8a220a8c10848e789a2133c1b948698706111a432c00b04ed1fce05082b104d11e3e14d8cba8e470b5c15645e98bd218720b8cb5b076105b60b8800d02d91c860bb8cf28cc71fcc47c866312160d7c1a888f28cc723e43f988f50cc61c841b187908e4323e43f988f50cc60734390465b892634222fbc175034212140a98ccd0892194c32d85f90bee34040db472191f219541b188688cc7198c3c8835f06a21e3a331c1cd03aa12140a9866310ca21a2331c48502a605d439087230cc6325c47f806d1999198e39181750342153c06c8903017210643318da11a662eca390c4930e42239c242815310cb0d7c432844891cf05d40d0848502a635c42a78d2701b224146d084190cc624245d9842312011c86392835f06a21c82432c6530bf20d4443288ef0e4205d44734d718986325c26c8901080e107c0368909072e35c26e2c04701a5370e056802499670b3c08d490d8a7632ca47ac7f311f223d41af890c91eb0d4447a4dc19ace0fea679c33119e536fe25484d89b7b029c13b4b5b80862d6a6ddc37f097d36e628a858c9b6f03ac0db4db580de046a6d9c46707fd1fce3f987f5092635043fb4db1859e039408d48e7837a35f447341bd81ca06f26d7c8a30b8936b60d281ba9b57011c1084da98bf202626d3c50d0a6a14126bdc0e71af60fe26d2c0e7036d368e2ad85590a09368620c83bf01ce367e0db85fb0c8e0f4a0d4c025035203d40e04d9d873e11fa222c44511f60f526bfcd7f036d366e279858e871b144c1c64d998af6163a6cbc0a301a536560c0819c9b270e641ff4d9180fa05fc669438f80920e3a6c7c47d033136360248d8b8a260e4a64ec397193936261c9850f07d9361e2cc85c49b0b145c5ad4d8388fa06726c0c17d033935fe22f83f69afb06946474d7b894206da6bcc5350a9919d624486749aef017412e4d758be606ca6b9c4c3194d35c60ba80e7031e17bc3364d6f872e039c6b7866c999b33342244d6f8c720eaa6b6c4bb07dd198e243838302a623f425086629ad7024c6b4c01502d1359e32785fe9acb0f8406b4d6387ce01241c94d61807e024a6afc01b02d1060e279858c829b060c0a6466d8bfa19343364d5d80860e3a6adc50d0b5935661e184be9aaf124c26c4cf582ea06840db48fd8706111c1e888fb8c92196247cc8f911f50ea61d48cf507a123e647e88f89aab05240e048fd892623f2179c38318090536179814c9aa7144c1c84d5187820ffa6a7c55707f5351e24984e099af124426c4ccd99e2063a657c4c109121362652c04f0a2e084264ec3bf07e9324e23c85ae965f16242d44679834206e233bc4c309b119d626084dc8ce700fc02184508ce30e24450466f88160f441fa864b0c89056e181815a8cdb131c6a3415f891e057a334c247199918c60f286308cc710e464e466185b6324a193c01b064d142e2688ca483ef142c0fb40dd8526037232fc1ed19ad09e60f6827887e307b41f841e783ce2cba32ec23f195d06ee26481ba842f078c10b42ef83ce0bba176c1e705d90bae0f382ea8437078c10d421983c60862135c1e504d509a60f2826884db0794136438586f20e120fac1e103e90fde26383f6889310e42244445887211120dbc4c9036d06f626481bc87f7131c1fd43f5898e0fd21fcc4c707f107e60f081f883e707840f940078cde001a31dc6750c75179e33a85e68c0719d430146498cda19222f0c66d0bc1118633884608c2719c430945c98cee1722323c6770c8d128e33c84a28ba7198c2e9462d8cd218b22edc6730bb5128e32f84a28b93198425144618cba1182003c5c9000d353628e821d83c608721c3c48b098a0e1a683c4cb1a0d352e24d8d3885eb07bc17a4ccf83ca333a662c1ed19892d460f58b50995b07b465642f9861e0be22f2c30f0bc90f1e26683c68acb07b42b2421183d20842107c1e9041d0e361bd838c87270dec1c9414d88820532105c1e9041508360f4820c841307a4104422783d6089a114c1eb045109ce0f6827289bf132c26f44dd8996137226dc4cb09b5136626584d8844b07ac112422383d6088a110c1eb0441114621d845088ab)) (q (ReplayFast.packedGroup 6 0xb0451d822f1451053655b8b01045e2a8209dc0610441000e001813b06de1334268814d146a03f45708ad9049e27a40938a6e829b053451f824b1475053626684d101fa05340938a7b049629ca0a6c3e3029a27ca1f1c24d04922bea1b7c13b000608ac26684cf09a2158c16a82b305b603f45228a41053e0a545148a31057a28b41ba8a3b048e09142b583e285ab133c265894284bf24940738726829b092c12689ee8277053412f826b096209ac0018a93052a04ec54e824714f504ee00182b109622a4c09d829513ee091454e425f89a2133c0a6837106de0bc419e831d04d609f417e8af105aa0c5452b82970522079c50a8ad90c4a027408380310362097a16ac00307fa0b5454943fd852a2bfa0a6c003029a0ff41638a9287fb053400183fd0afe18743018a8f06ea298a30ecad906ea29ca301c003045608bc1228a9305b60dd4533856b88ea0c9418a83170a1a279402e803f044a15ac048457f80062bfc54e857f05b62b922bfcb1f045611d41178245156a0c9418a89f700ba00fc112809109ce15ae2798def02ca16322b3c05d04490ff6549837514e6298c1158247045e09141fe44b3953a2bfc1158247045e09141f18ab487fb299c1f1c22100ba27ca0fbc05d044105362588e0105fa0ff414f82a3029a2bb455d8ae9141e0c3c18982bf15aa294419f8630829b12c417e814d160228541f18ac1160a0ae4318830f067e2bc20a6c4b10966037c25780b3040a000c11582350492092c0fb814d0ade2ada0a6c05d03d212cc110822509ea009458b831302990ff60018aff07fa2b941ba8a808963000c14c829115ca2bfc1fec24b16210f8e52b82d586262c12029c4cf00a622ca001c0031bed014e26684cf0aae2382001c2b3000602d413e82fd03f60b5c15283e30ad6014c522856f1469014e16a8053057215cc589405385aa02742b38df10c12174c2e38033016a133426584d107fa27a4082805300ea030403983a10796062c53781d9085e050a1fecae9013a00cc26684cf09a20ff405f80e501d2224216ac5671be2180c30e86090ba6171c3038635006612c465c8ad905aa2b841fe8359067a239c18e866887fb2b840d88a6f14a206541fe42d5997227a4082805300e6062c16a8a6e8ad737b4056885b04b5159e5508a8f0ada2a62258c4b115d1147e082805300e512c65508a451be22d2465c43fd899613440ec813d0ad62b7a16ac3fd146a278408882d487fb132c26881d9013a02d426684cb0206050c16a80c113d20f2c0298075074210ba0f0c34103c10ace26784cb135d0ac626584d103b90a6e23a84cf08ee1344196837084bf171c05f41f78ade27e20fac4cd09a204a407e41e1899e13441b74003899a133c1598df3099a133c2b18002826f015410e400384fa07dc15981f505fa000c01681f30c02182c301861d1bf204dc14d8b1a826f01a416381e104fa0a9c15282b10a3e159c12f83fd0a6a133426784cb0aba146c258865d0aea2ab41f08a67026e10ca1fec069099a11cc265846507fa1c6c0678121024a0ee453b89b711bd0ff6081811709a2133405180f900a214d426784cb0aba146c10d8aad07c20ff22b3c4cd09960b5408181170afd147e26684d10a3e159c522810b05a90ac626684d10562028c08080fd00c2048453382af14d507d615981f7058e37e40fa82a70c3e0a92158c4cd099e1c5465582b114620abc51642b185620ad45524715959e0ac4522461f9c0227e430f84cd09962c4c2ba857f9bb22c2a2b3c535099a133c2b341f5856607dc001827d05fa15fc14d8a1f13be286428481f50c02182c38a89fb115e281a4fdc4cd09a2147410d805100ae27ec05681008e2b133426784d11956281c15a89fb015a1c522bfc2b30afd216e26684d10e2b0164080461f825e2a0a2bfce01163512c655884b1147d147e03080a302010ace2b781f783ee0acc14a829314390ace0fb82fd00060acc3008615099a133c268826b05b60dd407e851f0ac62a0a28fc27d0a3e333c4fd82a11481147e50582a1159507de0018df904fa0bf426684d1141e15fc1538abb03ee180430586151c022ba46678a3501460404030805115520af428f457f941e0a6c572450b80ba00921f1c8af04b907de0f0847308ea11dc23281f703e615fc01b8aed07c616c452842b384fa07d428482b28963015c10d42b396220a8450c40a1824603f2001cdf9140637ec26784d100060282135c4cf09a20286258850a80072a3426684cf09a2000c16d82d701fa158c5148aa1057e216c38a4003951a09f426684cb09a22a3c1538e01154214cc159800301fa28a4050826b021e376454a4003856614cc13e84cd09a2040c062826b05aa000c050861f1452172c08080611512147e28f821a9c0313342678562896312c41b74dff90de24ec073872c9bfb15142824dfb9bf2280c14d8a9c915f1334267853d0acd15960568564896312cc25888ae9bf307ec6fbc4cf0996238a457c2f10691216e26684d110b6039c45745678a4e159a6fac7df06a2230238dc4cb0e3537ce2b18a1e84d709ac16a4b518a4e2d426f8c03303e537b626684d1015a01840804a939bda2bec56c8243152537be24d85ae9bdb37b45708247151d37b6120824b153117a629d8295198909ae2f4826a9aeb12540e88d06823f00f408f8d74936f102c20789b69bd7) (q (ReplayFast.packedGroup 6 0x2332629c2d904c9064e0358333032530f629185a4980310f46dd4bd79b720c52507c1ef141d2f2603f849887170e2c228445f81ce35ec22f83fa973f0394433441d878210746c94b8d877e039c6bf4b4988d2360a59ec15308910f361e689ee963f052c58dc04b02dd078602681e0903b0e0c40e4b1988a2354c2274b17840a0a92589c50f0a1a2282190c179191e08541904b11808a05aa57fc40f072e03ac57f4b0b83f60b641564b0582f206da580c4fd0a952bfe2ab8b9a95f70e5c6a74af182ea32540db4aed80b20092574cd8907d102160428163032d2b961ef838e95c31d3c08d4abb957606ea3b0c76103f61d7a56fc06101ed2b6668080d48813102464e49e58986107c4f28d5089b7107c26d4ad5892a136a1c4c3890e992b3e2288cd1089d2ade2488ab6879315041e44acb89123322560c4910732108c1d9417188460e64248817114052aee3a7811887ef13241df80e7081a0fdc0db845b0b9217ea55bc42309b12ad618d850d11cd282e20580eb14152ac620580eb036e359c5054aad811a0ee2554c04714492a962738d9a86170c2c61944f189ce13c2550c4f509fe1694065462589fe13ec1bf8624899b13d41be84fb06fe133254ec25914752a6602c80f6952b0b5c1bb4a93809e3612547c53b04f5083e025820e951b0c441a44a89809628a2541cde3062d2a0605180f694f7287404082648af315e42c784e70b4929de110822300c6338a539cc79051230f2537c4891992354c0fa4391875e19cc1c84a6b816209ea181c30318d91c8e0fd872294cf0394167811894c7143c29c854894af14441074a518a761522278c4f10a91291627484f90b1d16f62bd85bd09d23662520c059012128d651a8c00947f13a427c858c9477145414e88ae946b2f5c0c68b3c946305d46d2446588ca12fa50cc57d143128b627584f90a9128a62888210944b14541074a1d943a099250fc2d503f628766bb8092943314542c74a15880610141cc8436941f07a418a4a0b8aae33ca503c009001603da501c491084633ea1fbc3bf01ce06dc6b383f6940330a41418c5e93f72c3c2b68b1888ff2f041418bc881970df421e847e818b0314065802493f311a46c749f783de07ac19649f3947628e423f49ef887217224f4c31b062a15f417d49e588ce136a235c42509b6119c2358401097a07021b7c53b06dd144e01f8dd6837b05e40de41e18a2607824f0c4c31ba1277e0538de6920f01046e440dd83da0372481c2950cbd07d624481f491d70c4c48148e983a619d2337c3bf0cdd239e18d83150afa1632470c1ab0381219e0368cb28f1f070c0be819d19fa344a321c37b06fe190a3a6c4890982228229bc37f09f60df427a84250a6d0f9e1bd837f098610ac1f3472789861372374c5991bdd198663f8c73046a314a312c5bd097d15ae13d82a48a6f157c1ff44cd8abe1012259c259041912be2ab86b0894b2e345cf447785b60dda239c345097d105e20b8444889b37a41534435891a11420c0c49b087a0df42ce818108fd0f8e0be8d04872b0c94282436f852a1532192c6e90dae0d7c36383510d290b560fd82d704c90afe24b85ae85670d7c1b182fa85631b3c1c186d285371b8c36f83830dcd09e6053827884d707ec18b42619bd6152429b85c484af121c0a988fc83eb130422841e1889a0e4a0b0c0ad0a7a09da0a6c0eb03750286024850f0729014e02981e1029a014c135837502c20284512416182c20a1c5004161800613342688a2514e607d407e89e505ba1f5c1278a7a829b0534029800305aa38040b082bf03c30f8c1354161959e0aec1438283156e287c5508b1b04a624920a6c003099e23ac266847509a211942d7890701d6219a080c27304ea002c470405380a60dd40f0829b00a60dd40f0800311f2176418b82b1026a277c19240539502014c2ec800304ae197c29d82770026029c110835b0e4d014e12b8003099a13440b08261029a02b42f48cc5020209cc274800906b608342598052829b000c12b82e102c2098412b80030566053432f834113be0c5a0a6c4cd099e158c029814d064a0dbc47543258c4a2872029c4cd099e158c3eb862500a6287a159ca8103da144429d866084c3078414d416182c2028626684d10141058623a84650b5e095c25280a7000609dc27d84f909d207b406e834108e611dc2328d230b1a3404106878f062a04c4033816084af000c12b820311d22a0212bc4cf09a2095c2b582dd0f1e0b7412b874d06820c5418b8261099a000c26589df05660c9421a8a76864b12bc23984a508ca0c941f685b107611d36001865f15010c9626684af099612941d783ef08650ace2b88a7a84af095c15982dd0f1e1d34192834111cd1d360018315062e1d344efc50d11d11d3623284750b5e11dc0ce874d009a144c226816b0b1a006c27c82768e9b119426684af08e6132c25283ef076e10cc3a68a768f1f07b406e83410f1e0c52393c72711f11e3e0228ada8cbb029c3c741e383c61972492c0471ba52386274820c91bf029c13948af808e083242dc25b0fad15ae2b583708e4f28041478a628e3704b407e471580820832312c28f1539187e30485d300e5089e29382268bd70ccc2f5461d80ba089a301c30d069115fe31c8d2e8ad711d423b832d03c209aa258c52704450ff62e3863687c70dd4535436f956a) (ReplayFast.packedGroup 6 0xd9449141c983921dfc03688ac839301ac0378794834f059468c408586ca250c079808503920d944048c611276057c0d38257126d069e65d893282bf251467f8940810b0d94042879681e334ac691408586ca250c1cf808502fa0d841b284d1092a2a840d3408586ca1abc04283650d6203c2042c15f088605f40e4835d06c20d941cf84f7010a126c68288f7033a0bd404181f7065e1404667878f05d2169445342e985d222942d2cc11144a16a2174c2e911651406011816e865f05f40ce81f7122e1a9448888a9199e1e3c1978c6f189608e433044f786ca25121cfc3650d5d057e0e4815f073e19d465d892c873f057c0e4817d1a2a24ba0afc1c902fa33f41cf86ab0d5a057c49e439f874213441b28361039205f424a86a901e6067403c81a709ee1404353839f195233fc2d246a98d5233fc55041a7839205f424a819d034e367a47bc3651286101c39e408582fa0212476c22f18e119b60058210893f059422a4453808a114c0b542f385e623b2230c0e70cda16bc2ca849d08c2127c6d245f1834217c468e48ed921e23b447c4645877e10345c680b907a719141e948f582ea039464e81b691db0bcc1af88f706a21fd2433c4c319991fde2128d9e8f23121c392c06d1add198e0f581e904b9192624a89e085e70bcc47c44a1837e03f21c6cb5310cd0bce47a85a90942074c66688e909861ba448589050fee23d42a786490e4a32ec480838d05e519260818c928bbb068407285dc894323d42498d4111ea124c33184dd0986351c20386750fee1e44482890b090a2cf432c864911da1c9464d80b909420f4a476c8f50cea242c0a984850926137426189051a8e32ec212890111fa2422331c5a90cc616245f987f706aa23b25f9cd7711e92f965f9824717c930466088c6f189608b46164c119886309411a8c10988708bc1208c4296732ce40fb8bf0994300fc6b54c9d8e9e116a2f6c5ed032131ee0178c9c8bbb0b3c05c8aba82d316240b441898032008c0c480ca882301b41cb80e90822046c2ee83fa989b164c24685ae97fb0b741bb4bfb989a090c62042298452098a174c2e9065e31ea5fcc42907d92fde26784b11b7229da0c9c17703252bc60d28af097cf01b464a439d873a03f209bc145026d2cde00980d2850b028c66c41a983522e0a0cfc28317f105760ae8bf7050a2f9a0aec1a904fa067c28884b302ba0a1c59b44b3808212ca5fbc27d17ed057613e815d17ce0a145fbc54f17dd2f9e13e854f17f12f56143828f17cd0576143815c8edb13e42c9415d97f601a413e88eb17aa065c3b681b1031a05723b6c28717ed06a61438bf8833f067c13e854e81b309f406c419f84fa067c06c8b82833f2fe41408bfc82bb1bb405d876c810b02240cf407d82fa0214650819d033210c403e815d0351364e24884231b7e364a204c40910d136ee1cb841107f536e625b8d868c972b5c569831f154d111e0a984468813194c32584089b43075465348f3894223ca64dc153090a326a0d9c153036503c624d80f09b3f074469041c393f237ba0d3c17d038633f40d38d128be32e342f84d9d892e35026cdc1c906ed083e28a820e993b141c64e4ca1811e32826ccc2cb0b1d363e1668557058936260bd815d1a09361605280d49b071d2416789288c7b0ac436640c38c7a030a66ac4e719a935fe51f8cda9aab16746744c9582a631fa5f1c53f1b961712091c1350246070248fcbe3123e0d7c4a1478f82fa06743c781291aa92f8e1a88804973701ac2428c9501311d5e00682fa86170c2c5f14747872e10440738b9a88bf104c22f473d838e348238dc1bf0e35136e26184da8e0f1d1c383835f0ead1c1e39e83510e0d35ee6ac850480cb01941124d77892635026a9c17f00fe32826a7c47108c6066a601c4c10ce629ba064c0c901a200925eccbd9060e300a690c49509c13436202843099f7004c1124137863e04da0fcc22f03f1047e6d0811f076533ce0e58cba99af10b466b4cd1890e3432667c17d033a1e3c0d3c12b034e07021d4c569075133360e98d16971b192c2fc81a1171903ce21280f282b305140ac4cc9892e124c21b461782f2185a662c149035d32e60f481eb04b531f62b085c48c2f0684558426984ca097402e8228826f182c310813709c60bba10cc2690c2e0862055c19d0332016401f80aa986702b41394c2b888210ec0b7460d834a2c12107c313041d078e28381e3070a18ec3064b9199722e42180c30118560c1463e430185fe0c04619458f842a0b121cec3ff08060e7407b44358b2610d42c740bf806206c405f4c2f813a030210dc057056a086a611cc23185e08e46074cb985120a3c5d54b9198520a345c8486799c6367229fc53f04e90fe61df840d01d20fe42ee8d208b9305240b4446b887610fc2c9445b8836219a1f9c45b07e61722079c0f308d6072c25484ad080211ec0e04cb3877e103407380b90342367a655c5b70b8932761d2838481e303c40d3878e8a83150413b4bd797ae0c62649c0d919ed117e32585f908bd298e00b801d01ed19c62c2848d0ce111ae0e5846a87b30f645314869890621a2535c54114d5056e143815a893b104424e4c7f890a33322bec30f0afa164a639c467192524e607380e5127131b62cd85ae9797012c1084b6f8a1a164a46acb6f02222f2a466c71d00da2352455c8ab01d6)))) (q (q (ReplayFast.packedGroup 6 0x28bc02b8d4d158d010e01386070c5a08bc6658a69008607c40b78441087e013455e82f7063600fc21d86a882df07c401380430c0e0a3c0268abd0c6a10fc220816f0622293418e81b105f60cf41ac4311845e0cdc013416f8876110401f831102dd013610984b9096e10ec220846f08e20b9c18f832d06920134526803f0a3f05ac284c19514d10136220814f036227a44054043804e00dc561803b0c12174c2e3822f0426279c02a804d00ea29a44f383a3158a013405a803b03e210ec14780430282075c3838a2f070630ba021c2a510b500de30485d3006e2824021843b0a12147c4f383af1aba0f74564451f806608bc21d844100aa01341848073149a062c0b5404d820a1aaa021c22f008601344f38a4d00aa0634184851f0d5704445178a6903ae2ae2284cac50ae22b1a0fcc18b0c3e293201bc43b01422b22013c027005b1424563402783f2009c016803713ce29343558a688d5b00f421e844101462bb2355c43b08821aa60ca816a8d4f11bc23881ef03d6283c4fb8abd15460c7c359461f88761104588446588c61192184c231005a0c240c6861f03f104de09b85d08d4b2eac1438c5e8d431434235469f89ce13a42af469d8032007c07b4371890634420ebc375025a06fc0eb81bf025a1c6c1ba81dd092a27841b88835110e24a43a485dd13391a6623c85c307fd0dc61b885ae8bbb10642ee42b9902a0ae44ae89130e6617744394649802a006c07b430b86160c1c1828bdc88e719240eb43718b3a16641b84347868e11ca22ec14b02d50fce63b856918e90606168818083c711741f9402f805e078a28fc0290a3d111e24284468d2f1224601468985322432343c4851679133626680ca8a6f14dc06543c985462492058c0b10791150605885408ce3131433846438c86032a340c2d7143d16960048a7a89a3166c6f744af89ce13cc2cd8c4c88a305d4392438b97220b0615682f280ef063403b408586da02141b942b992ba106439942b7898a0e2a14dc2b70536308c11a823d184d0ade15b8bfb0482091c62242b7981e30341258c12853708b411988ec84af13a43b641898312316415c8bc483130adc15a8bd2830b311c63b82c11799060605b811881f7228418984508197032c07d818503021a741af86a0830b03ec34f80cb8312032c0c286dc81970624344835f064a095c0b9817901961b0212bc1890d120d7c192869909a2095c6d08ccd0d021a1c0b485f70dcd095e1bd84fb09da130426186e30a9232cc34081d519760a6c60241a383aa32ea0c4c1810d960c9434481810d8603ec0c48ccd0956068a0d5c4850bf6327c59e41858d1213ec27a85990ac232aa07dc4af0d120c9407d83650d0203ec27684fb039a329c26185490022007c06a83650d4e33dc34c40fb83021b0c0c286a50d0a19fc0088023003e006434781690da605ac0a980fb0d2d061633f84d10826124c0c286bf03021b0c0088023003e071c342816902d61a3c0bb86d302a6095c64b80d50d9e02e45bc84d5035616dc36e42578d0a095c33f44af8d12060425786c706ba1b5a257c181095e1b741b486c2895f072c27684fb0926341c2a484d106f613d41b2855d197616942578c828d4f1b8c1b286ce8d4b05f400f801901f6238234bc4d117760da407486b087f7046c2b683fa8d2714bc697466f864a0f9e1bd837f09f613b421583e7098619bc1f4469182ea06846db46898db20604364835f0dd51a0e0ea8674830306041a886968cf70754630466f819e152a330c1751735189662d8289183516960e58c610cea0a6a2bec1f511d61d32280c1a515fd13de03684f7092e1b3227bc37b06fa01a403683b70d99131e0d28a30836b3784179418183020c920d1c59909f613d463e418189ee06d40c08ccd09861ba43714181892606d40e98d21199a12b428084cb0302134426383bf0afa1ba434c81a313de17ec3508d7d0d8115f647486e90dcd140600f801902fa36040e0812b01f506d60da850106a21a22280c4f706ca0d4434c44f786a21a3a12bcbe70d9906d626884f70a0206d41a88682836b095c2be81b5031115f60d283f70d01095e0b481b503aa32ec0c482570d0d062624984cb0311095e34c86e704ae1b7a280c4c7034a0efc34285010bf606e2280c9ef02d21b4a1fbc17507ed13de0d281b5067a134427b80e70afa16943428175082636942ff864f0bc2325c28045a58986124c265843d0046007c0d78625031316641b1818889ef13dc2bec3510d2113de24984c30afa13dc33f457d8986329c0ea83510cf51406366839700da0fec2b7811a89ef10ac26c416986f6004401181f502d21d32065c59d01951156246858908a9134627b86d0893f0d9c1b48188891f162424741ab89a206ac600448f891e127a065c4cb0926032a0cfc19f17dd13de27b86c506a21a4a27bc35f0dc906162ce84d1030a032a251c50309da13ec27a8394888b26942ab892a887305d43c843d3872e0e0c337439f8a2a15f217ac377024e06fc54c42e9852212ca042c365010a07344a1415f80960832042c08506ca250a042c2f5010a130c6a18ca71261021617a82e9010a0d94396815f1266251449b84391a8e10644048423034602e449d84c7077e128c1e942f5810a0d9417a872d083625146538809098624dc05c8444865f107c26f42f58cea0d944a042e986ba) (ReplayFast.packedGroup 6 0xa3401b803300620bf451c8b590bae01ce3028df1152101460188555006e00cc1468073045a0bf40f986090b8e180430585db00a228e2039c28d144e2d642eb85cb152e015e11c807280a3027408382b500ae086c5ac80c1042e03b4077852119220efc2058d6707e900de01680010062295414681b1006e0a6457e40378a7a07b421f843d02c2372c3f68a3906820ad418c8aab0a2a01da018c28d006e00b4000853d03da10fc21e80310a4e141410182070a2a12c46858dca806300dc01680010a7a07b421f843d00621414101820705361f5a018c037005a000417e82a1067a01445258281036200c431b85c716b228ac0b0829915650146150851b006e0bcc14d802d000207b417e843d08820a640fd820504de0094028821d00b2066c157c1b114b5066e2318471033611bc3af8341065a1f6c18f8a53031a27aa10ec33d14b607e40d886330b96087418e8341055d0a8614d8037005a000423784710aca372c14c81fb1566296c0d887d9056a28f4150830f065a0abe3ed87d9063e0ad451b429b846a092c5574037806e0c54016834100010a0652581f983620d6201bc2c7005a00040f6831b007602d415681eb0a4e0a6c12e851b04fa00cc17e84410aca27a418e81f9006e1804304860b0b8e0a0410d8b590362292a140c669147907e65248a27150e06c415a87d8807700b400082c7062a372c17883f1051a097414d87d6805b00b42b98a58805b00ec14081f9061e00b40fd81b1162a0a86231846f0b5a092c3f442818ae62be2019c0330062292210cc24b152107e60fc857315e500ee1408267058e02d401d41f984ce12e425b82e7067e0d240fc821904b715bc52e4219867e12e405a84b704ce0b9c1a481f914aa283c18c8281013e0b1c12d851b0a4e2964525824b055e0c7c10c425b83d6084e15482f283f30a0404f8267058e02d417e81b10fe20a940fd87dd0c620b2c05f83fd06b107c61218af883d710fc21e8da682b32a7c2b68a96812308e454b40778a4e141201bc033048207ca016c28105e500ae28a80278b5e1642000c027151600b4000831315a100060138a8b005a00041878ad08003293455e81eb000208ac55f8091005a0bf403b8ab9004e2a2c0f4818d13ce1ab412a8a2f15462b1c18f80730b9a1842000c1eb045600dc5268abd028a2afc01682fd00562a8c18f83350c5218ac30586210bce0bbc0ac84e300020872015c1eb045600dc55e8a4d157e00b417e8027151609544f3802b02b2173c317833a83d7009c54581eb012100de0488027151600dc0f5c3c9159100de0138a8b005a07ec52684b709720d2455e8abf012211c423182f3069a07ac18f8aa304aa279c0cd8ac7026e063401b87a283d700b41158abf05fa26cc0f34091804e2a2c04880410876110428f807715722afc563824b03d628242378463149a06c42d787e883d7024403b8ab914120a340168027151611bc23181fb04aa07ac52681b103e20c3c2d687f483e32a8c55f846f08e22af4196831f0fdd07ae5518abf004e2a2c237847108c60c4c18685ad157a0cb418f88f0812301dc55c8a09051a00b40138a8b012204460fd82f2812328244f3807715720444048828d005a009c545843b088211bc23181eb040a2afc12481f1062616b4534871d039e05aa0f8c9e700ee2ae455f824914120a340168027151611c42318a4d033606c40c6876083d701dc55c87d704922afa048c07715722824146802d004e2a2c048820511f1024621d844103d605ac04841ef846a0c7c45d4127824e2902048c1eb00ee2ae4504828d005a009c54581e9097212d421e8441149a06c455f88f90ed607ec0c687df13ce29a411a8aa300ba00940488127016507ae50481eb149a06c403b8ab9051a00b40138a8b157e23e40fd87df04962b1a0f5ca090a12009c545802d00ee2ae41468abf11f207ec25b84b9061a0d244f3816f849237d209bc43b08da118c1db83b907be2a4a097c43b08822c6a03bc027151605bc09789e7004e2a2c238846315a223ac5268077147628240d88abf033606340f5875e80ef04bc4f3802715162b444758a4d005608ac1298aa3157e2b1c02a851d026e2b0c1d280770ba2182c10e831d063e179455e413780aa009c54588eb149a00ac21d8b3b194a0e8417e830f00ee04dc55e41eb849e2b1a097c027151604bc0b7c29f159104be0138a8b0966145456840738a3a086a026c4a708c6136201bc43b006d00be1d2802e808704d40ef4027804e2afa01dc2a505e5009e0138aa303d610fc21e803b159a149c56485350a0a1434568403b8ad22b1a01bc3a1074a0e9c5618ae5158900b656886a11591009e182802d00e6009c0eb8a68804f08bc01386090ba600dc561803b00862824026831f157a07bc03986ad13ce01540b780a3042607c455c825b05120bdc3eb8a69054e06fc1f08cc280e7010c504807303f204bc53441f994d208bc0138a2f0c02182c0fc8ab90436147456341f9808607e45044073804e00dc561803b145e015c0218a090c12174c4f3831100e6042c5348ab903f30dd417182a1159101ce117830903f201ca188c22f08761104081830900e629340c58b1085ef279c561846d08c62b141d983a3022e1c620b7c103024a01d41d18ac4809b010c50480270c0e18b4300860b045e0cd40c5861f149a1a9c0c689e70d5a)) (q (ReplayFast.packedGroup 6 0x2e41e3841907f20cac1f143f986be25021fac42309c10cae072832b14cd0e8e1e383ab03aa0e8c1af8cbb137d0f8e1af889687470eac0ea83c706be276c6a38407084a274c44b89410746359c19d43c7878e0d941a8898c878f0eac198833506a221ec48e85dd0e0e0d5c0ea847705e50ece2cc8d5b04c10eae1ea83aa874f285421943a392821a444e943318662219c1d186e913b10e8e198886713ad0cc61d1833118c21c1c6b98c9713b60d941d3433187aa275c4c587bb074627642cc836511260cc415f89ba8663213c49e834d06620bcc23b870687470f1c1d183e303f20fd21d1c3c707660f8c2618c9703aa0734383888b07ea0d7c6ab840707450fd664b89bc87e316a42cb8592878f0f1c1d983e303f20fc21e3c3b307c607341af889707c6130c1fa8d57080e124c1d9835f03aa1c1c4e983c70f7d0fd61d983f186be276a1f1c3b307ab0d7c4ec43c782ea121c264839708c10ece1d581d50e0e07341d98c970986276c0fc8d57080e225c1d1c7bf137e274c1d1848700da039c2b4811a87670eac0ea8707039a325c6bb83a78f7a21441d3889487570ecc4c5411b88360e5c6dd864d0ca218e42f183ab0ae6046a1d9c351109d066e0bc819a874f26f4198893e87471efc4df89d30872225a1acc36503b10cf61078242867703ac57d40d18a2a16b2066c0d1162d031e06380cc866f0f7c156433593920cd4446899906ca273219ac3350f6e272c37489cc866b272c19b88d913320cd438381d5197626d403884871a8e101c212852f138a2734697835f0c7e36a44c3433793320cd438381d517f90cd64208935066227344da8d9d13950cc620d80e5173e0cae3a78cf486532ed41478c3886230ab41528b1314a10c260588346860b0ca4195838c860707d40aac3df195d02fe0aa80bf0ed50bde312828305ed0bfe25484ad01650bde312827f18490bc61be837f07fe032a177c2f305430a84614827f183d0a861448a0080430a84179400f801e00840b58a0e85cf06840ba85ed03650b065ad828d04fe2e9a15ac2c1056a2f82160c303056b0c1c17f8bde85431a9413f828d1745036e00d800d01b50a2e20a838307a90a0613a827309d219b2137c08f04c9096e00d800d01a509362e484be82170b1c08b810b11a9060e2738182849332bc26084890876132c3398093084e2adc1d781f5020e172460b424384862f945f8424384862ffc1178bec848708cc11e8bea846f120c037852f1a6d08d60358333167106660cc817b13d106ae0d5823506be0b5c10341ab85ae08d41b2836306be08dc12482430cea22a445c885d118a1e0c0de81ab0fb9092611a8ccd098608dc1af836505ae0924454885d0fba1774461424985ae08d4121c3511aee1fa211bc23506be0b6c16b871706a21bda11ac23506b60b5c1244235846e08d416d82d70e3e090c1ae824991960d443f54243917e218c07281bd0bfe178412188dd192e130c46b8ccd08b61e32121c5dd0fd50906036885e846f0b5c471423585ae22ca0b8c5630d3e05c2116c55707f103d607a83c6843b13cc65e421b894e29da10cc1cf0106065a10bc17f1791081e46383510fcd07e624989e083e705b422e8316828311f42348141027e06720f8c1c707c507ae288829f09660f741dc8b3a83c7125c1d941b98b16113a0cdc49d1b49055e0048d6882ab055c0a887aa820f002c6af40ef81de0d4408385b7128e05541b2887082ab05542db8107128e03bc255819b0926368439785b7095633343cc84d9034206e44a585dd122106e60dc85ff0bc2193c2fd8175080e109c4f08949129a121c036874701ce078c1fd8450833716dc083894e82ab16dc4a8810786aa03be08380ef0dd22152083c1070ee203be07781070b6e12ac666876506961da2083c10701df03bc6bb8832820f041c077834b02a905660d288f482ab16dc41587fd02aa0d8c40c4155895616dc1b287cd02ea368437f8599066206f42fe85ef19a20afc4134107902616dc406880f06ca1f240d284ab01de368437d8d9d102223d43fc40ef902a16dc076c34b105902fe0aa8830813b073c1bb4091892616ba028c489159d00de1528b8905e500ce288850d061500c620f83c11ac63512016c05101220b1c05a82c10062096c17e803700a200cc048809d03e6181c31a802d067a07e2016c2fd005a000401b809100a200cc04e81f30a7618242e38cad04f6026c0768107017d03b6018856f148503061d78d5c813b0144018815881230144018828b02b1014601889fb005a00ee3448000806f00b40008051006e01cc048803a80a300ec11a8afd04fa00ec11b822d046a08ac5488dd513d900ee146803b15660144016800100e70a641794051813a00ee01d805104322a5a028c24103e100ee0168001007608ac0f6807319f6014421e84410082142a03bc1ed087e10f429d85110a0900ee01d80738492093457c403b807601464f8824b13d900ee273822b005a0004020820d053200de587824b15f900c601b803114a900de01d81b1006e00b400081ed058e058405a8565055a00c4019827d067a01dc028809105fa0d640398632812308b4048405185fa014454381f30c0e18d41ac40778a4e07ac18d405184562d4404e403b8362014403b8037005a000416380b501820ab401d40c183da0c6c0f58527013b2a1c1218aae80ef) (q (ReplayFast.packedGroup 6 0x36742198314883b1aa4205c35f0d310c8e3538759128610ac2ee80e5037a273c2ff85e10c360b142aa85c7083a270420d840a80ab01542d442c390ae08dc24d8bf706ca34a41bb8241100a1f44306881f0e1220ac3558179042a03940d28d89090e160c0db815905f617ec2fe85ff193e189c30d82c3067e0c8c6248457053e0c52306c35f10ad08de11b86b306c61b0c42c42378d6608dc30686c106ca1b0e1a889928d830d4443f460d846e1f4c1b28858846f06ac35986c1046e219c3068351124217744c4460d86a21d0211bc6c10d661c2c410882d02f206944338d210cea21142038159100e2ac4072884b0c1a0fd42fe883d0c7208da360c6b30d7f1abc42a41ab83560dda359c6b306ba1b02359c6b306be1afc42c46a18e3e1a8445946c186be227235fc9d10eb617744a246b390ce18422f5c96910fa17ac3d242b786aa254a102c2050016122426082b70d2d0c8643f81a1191e17f42f787a71242064c22b83208d63202410a88228d5f0d444c746ab90560d2c40946a986aa0d444a7439b8802100c1cd8ce08d4f0b34169872884830b3416986f8839301bc3d982410bba072219bc3dd066d1a963bb877f0bba1e1a350c5dd11b91a7e1aa88b68d330d544b1469795b20c42349c69d099919ce6c284508cdb22d4297895a8cd30a9415682710a9119461b189dc8c9b039448d440b85a636d2165c2cb081501561078055032d18fe03786928c6f0bec5eb463589e6060c541463388d2167c567463186a2260a2edc35112cd0e461678630835f02940d74125808e176a060c3910181028e09280a28613165c184445d88de117211ac31d046906666778198823b0b4c08e41eb83d62a4a028c4c100a112be2578aa4808b081418d8045054918c6169877e8c5f053c0a9831b0b120562315c0eb0c550946297807104a118b62038caf02b1110e2168d9e817f110c0a980be829b359c0a6462b8676359c6d641818342039c6d2874f030115ae16785570821131e263874f0825017e1c9856a80b7016c02f8ca8831f12140a9818e8827104c676415d82ba2e0a24ac4951b2918962ab83d288f7071c23d4115821e0454590411382262db223dc4951b010a5627188d680cb11ec03240138a760a54009854a85330a64658461186be2772305cc7308010bfe17f8d1285770aec01746098dd207620d7c25b035d181e5978158889f0df41bf844e8c0b0afc04940a38546028c6b243ff87fe1a641cd8dae852714342d44061824201840df8a80844b06fc149401389ce13a400982248c03002459b45f1814e0a5c6e245ed99a611f46f745e7853a3712171c27d05c501560208a248053015401445e38b320d7c16d8be28bbf12cc292c5150b5105862a0856319c2058429242098416082427488648b1712ac6b640bf817e1e6a06ec35f01b914962928400813f0dd40cf4035813e00d2111c2230442139c004820c85571714655853e836b0aac0da4581859e2022184c58119cd02c605883090b15148e29185ae8bb7082410685d78b0e16a213ac27d04e9174625785a88027004c13b403d807a099203ac3fb08ce2782014c02900e90e1623384690a5a36ba149c0ad15bd07060e381c080430aa40104095852636f202cc0590129030e288829f096500d601a80c30709025609580948b9f1ffc167870087eb12441fa41c182fa07022e6c9b7137210544e345c793aa155c4a1424184821dec0378776848301ac120425f8b8e097c07280eb0e89171e387888301d221aa2dbc5b70e0a03ac37c45b781ca039c40045919012155c426458f908e0e0c41f458b815e09ea2bfca6b16bd15b624a817d1a7900f601e8a1c8ad70fac1f484bd087112c621d84b08a430b342c7451f81721cc228dc1ff05e5142e34f80308a13327c1c0844683830704687450199421a5a271c06d00de1e32206c40d0be102261878a1880fb022403e42f5815a0bd224fc4cf093d0a9e2608489055a0a9c0538ad88963323456c449d994a15f216cc93910da03a444742b782ce0ada10fc2d905e5061e0c3821f0659121e24d858902ca27e42d64461887619c426283bb1af511762cd8cf907763562228c43b16262d12227c401019510f62a2856a88732ca42a5408981123602219c483130910ae4bb88e3042a250a205c21502ff2b5c53b8c4080f305fc03c819c8063130c018411d8832120c037852f0706047469883ac87fb07ec18acd2506290fee20f8d5080cb338c03243f98afe177a1fbc4c305560fbc1f6842716750f8e2a38dfc8677103c19d4191832233c422342ef854e0bba1eac8a31b0d0f1e6d180fc838312b40e043ab827e0faa1d1c42b0ced08b6167822c866b05644d443319416359c348415986620cd442986e902b10cd6428833182b20f1c1f183a307560f546a383c706be0d741988335112e25d44a081a102f217745588707084a274a1f1c9db06be0f1a1d5c1d307a90e8e1ad83c68433058c10c4159874605641b2885282b30e8c0ac882907460d7c429415987c60e8c3e78707034a0cc419a876f07ee21240ba83ab0832056441c8491156e108c1cc84a90802037c0db85ff0bc2200c6d88069077105661d187cf0ede056440143e3875607541d187cf19760e8c1d581d50ede05d441c88030a0221242128d4710a10e8e1e3835d07460f1c1af87be87470cc419a83a30e0e) (ReplayFast.packedGroup 6 0x1a4c33182690b52165c0ff81fd0b2614141dd84c104e212c415484510686172404388170e6a21d448a85dd12bd021e15a83550b021c3202dc1270296016c02a82d7010e0594102868082cb01540fd82d705aa169401e8d61156a1c8a043c05503f60b5c2488087040a325c0a3c4c109960a9c3398310810f01540fd82d705aa09a404384e7030607cc47340638f3a1954439405b8356049c0cc81cd0296015416b835f099605940fe81a5087612240a38aa50af2063c0ab805b14de098c4f08063071905960cc8127039a052c02a82d706be097413485290a5612bc0b281a4836f0df41bd83b08357049c0cc81cd06be325c42c8355057106960ac8859113a19543e14199952a01520c7c0930451051e244843b0996349c5658015028e3284672826282cb349c56581471951052e093805505ae074c1bb4127824e0d840a5805505ae05920a5c14b1a96049e093818f038a049c0c7821b00aa052c16b860906ed063e1ae818e8327162463f8158831f015416b816500aa064c0fd814b06be049c16b8b2f04de05640fd889b0eb2250c4e081a1031e0394167841b090617ec55d8c9f016a0ff41a082a48327102c093418f834206ec647864c82cb07641bb414b824e1844357413b8636052c18b412790ae0d9442b87d110aa166415f835f0e12201441581a510761ba447a8770810b05940cc40558276021402a812703a607340c7819306c61a7c59781590f1a218c2fb871e832704ec042836311c9063e09d808506c61faa09dc08500aa049c0e681ab032604ec431871f031622cc350818f192e0a520d5c19300aa049c0e6813b010a35dc38e88b110c2063c2ee88cd192e236a0c9c055024e073409d80850fb61f1437b87d901ca06f42ff864f0bc2116c3f08c970fc610645058db10fca01a4501413b810a015409381d3039a1d7c37787770f021dfc35281bd192e17fc3c2864f06761e240fc878a824f0214103835f11c5021602a80850356049c1b181cd03a604ec0c981b706c6024411b419386b6049a09dc35b0855049e02a808503560724093813b039a1b0c0c981b786a222020c9c65502b22cbc1a882b68277074c09d87c2824f072402a81ab010a049c6bb81cd03a6064c360806b046a0ccc1a883208327073438887370e5608540c984cb1a3605642448375059a05fa093c1ab039201540e98085036e124c5fb8375024e0d443cf412783a6073409383510ef1049e0e98241024e0d443c941278342323c2ff861b01ca08546cc8555024d09061a886f0839301540d581cd09960214120849306be04ec161833306ea0b1416581c8858b0b0c19987131a360d540ac8b2f0e690b0e39c887700d6063c48d41c990de0d5468d8159165e245209dc493039a074c26586f507221df43cb80e50f42085464885ff0c360b142aa8375024e04ec5198a76824f074c1c881cd1786281c07e812703f2364c0e48b42848301540d581cd03a602141af87c3113a08de3ad806b031e251211ac18f123106ae02a8085035607641ae81d9038b0d9410d41ab835602140e2835b04370d444c841c5835601540e2889b010a06ac191897683571ba4042835f0d5d021602a823503a6086c3ba81ab010a0dd40e687d50e1a01ac12081d306b608dc64b81f9012e12842db8b2c846f01ac4178809108e0264072841915c1021602a8235039a074c10d80850e1908d642b821b835635dc02a83590dd206ae0d58858810b021441141ab86c6215402a81cd03a60d7c26783750e161dcc035882d0482208440387d306660854072817f09022bc20c7c17501ca33d42fe85ff0bde17840c7862d1b61064e199873682f3166c15f40858eea20243ea86b1066606f42fe85ef0c4e11640c940558356086c042835b02f2015411a86c301231674048423586c21aa44ee87591aaa1f040ac85f71135086e0bc808500aa0d6c1bb8361058e1dd438687d5101220bc0358857034a23d4263883f07ea21320bcc363010b06ac19e823502f202141a8896c810b10cc19e817905860ccc0428215043608dc3ad421b8996329c249821b17e110ce19e823502f20154215c3510f510cf611a81790586015419e842b0cea05641ae865510ed10ae02a82c302f208d419e833302ee19d469a8158867b1f0c6b9835d0dea1df43cb85dd0f7108d60bc882300aa05e43ba870d0d6208d20bcc2c300aa0d7c33a8179067a10ac6bb835112d510ae0ac833302ee34d219ec35f1aee06de1a887a682f30d7c1b28179036e206437e87cb0ff6069447a88211b3a206a0dbc35f02f219d40ac8365066606dc10a8235167201c43858d9d0e0506de37c87c70cc21ff20bcc3650dda1da43b3875d0ec605e40d280e50ee606dc65385ff0956186c6c385550a410b0e0d5833d058625da11bc23701090cf616180550f82247c10a82350eb10b0e1af82c3103e0d444b442c380aa0b0c1af833d123e085411a83510e7d0cf61a887a485871dc43848805046f085411a41c38c221afa02ac1ab046e352c1618237194e129c265849b14ee1ba402a83730ada0cf42d44055846e0b0c65384a70996126c53b84ad09560ddc0e182430522180c02a42c3846e352c11b82c306ee0d4448f841d090e056421589770646226c1ae89908857362424d835f1a520d945fb89690e7e160c43e821505f606840bc80e5036e2fd42fd829f193e))))) (q (q (q (ReplayFast.packedGroup 6 0x18a042c003010a0bca07bc43b196a1434699844b087211d42d740f1853a32c206bc29d04a622ba06ac01119aa152c27e853507a9034e610828f1749032e61a828f1765024e001854e802f005c34683550d6d005e00b801d80060d4c1794017802e000c17984fd03da07a4277854b054206d41ba81390d7a351c35d40178d46005c049835d0d69005e33e801d002e1a6c07b80e500060bcc27e81ed03d213bc2a5847e8127000c179834d0d15008e00881ed1b85007e1478c1c80332a0c078875704190046008837b09f613fc281801f09ea13b404980030a960e542448683098215f43218ad902750046008801901961b8419283e700460d9404940cb864a13ec27686dd0dc6000c2a586428023006436c84ed079613ec2a484ff00321634065801106fe0df400f800305e609dc635827f050e31e45dc8ddf01ad024e00c86d88047032c27f837d09da0fec00a8adc8033006433783250032032c27d84ed084a124c29b844f05e215242cc87f71a8e127c090812d0aca008200dc01b0bf5006606980d50d0a034c33f80190d1e053c1bd815302a21b4c22a86b88033034c06a80cb002200640118093092e06dc21186d68047034c27d84ff0a0613d427684f7072a034c06a80cb06f600440118169158205ac3668b3108360ac420f8b3281a713b400184fb0a96000c27d801f04ee004406981270d26133417981bf0351049e2cc85af09260c9206ac0d5024e051c0a480030936032c27d84ed09b60ddc2a8813b0bbe055e5a48dee8293051c00182f306ae1a520a3c14706aa1a3a0a3c12701aa126c1bd84fb09fe140c27a84ed0cfe1a3c35c848f072a032c1bd84fb09da136c3678549017210645d98bb1084618f2093c147024d04ee27d801f04ee06d2093c0cb06fe13ec1be801f09ea006407b84050dd2157a06ac49b0196004400f80d301aa000c09d8127028f13fc0e384a28277004400f849b01aa032c26d8324824f27840ee410787c219da076c97f12f20e0c4bd40c189860cba058c56f190d02665e0828f16e102465f7828f170502265c38b9d048e2e82043cb8105122df2042cb9111be0a82031c353069e203202acb9119be0a82022cbd516fd003614a871e8007003416d8d9b0005006e64f85f303660f342234003801a02140ea801b039e015420e8351000626443d2887d19d619540ac400380aa006c006808503aa107416d8003039e0d7c1ad87c1008a07ec2eb862f0cd202d444d81a11ae219e200dc003001a02140ea81cf00aa1f4442b877110860d7c41580990bf60d2c64f88131b3a33ac41d837102b1000e02a800d010a073c0ea80870006022410d800d019e0b6c675815906c6006c0fd820706a217aa00dc063003637744f4408980aa0d7c0068085010e000c16d80cf03aa073c3e0835b12ee05dc02281fb006e18bc1a0826b032601a4629404592ee05dc47183331a6a181a001c087001a02140ea81cf00aa1f44306882b10ae1dc4001800d05b633ac402815901320d8c24285fb0bfa207c64f8613008a1f9c1668215066609440bf8497107501166758159001a0b6c1af80cf03f6011403183150b06006c1594087801a02140ea80870d52021c006808503aa1aaa043c35f001a02140ea841d10ad021623b800c80c710f4156405b83422c1202ac00d05b60ddc0ea81c280a323cc64d401594c61a741e3400d80aa0b5c0938015001a23a40fd8205028e325c50e400d824e003400a84891a72049c00a88e900aa0b5c006835b06c60d8424484c1195e10ec265805b03fa014408385c90122132c64b89e1010d01460fe8caf091210ec0288acb09f216842bd8089030e092404284cb192e2784031405b828e016c19b81f48123322422882a90afe09ea043cca100c50216058842314dd018e182826280b7051c0438ca104c901160fd82d7063604ec6ee81f3162201145478722802b0034093805505ae0d8c1b0837703a602440d2400d824e015402d806303f6003400a8caf010a059c02a82d703f6051c64b8680810b130424481fb05ae07d40dc833701820b5200ac48903a60212006c05500c607ec02d812705ae0ddc0e981cd01da00346ed837305ae166413282bf1ac1003616b8377039a074c0fd89e906e6003400a82d70b32181413240ed80c6016c02a81fb0c6a0b5c1344063824e015416b8377039a016c0318d7706e5018e093805505ae0ddc0e6805b06e6016c093805505ae03bc03184c101da18cc02881f50b8a13cc27c8caf091215844f08423196e051a076c0ef00aa0b5c1bb81d302ae32bc0768aa5148a092411440ed8982122421d84cb15961d346938149097e29ac1ec83d702c9018e093805505ae016c1bb81d302b207340768063102903b61aa80ec81631304244843b0996014456584f90af628b4058816589620aa20a3c4c10912051c0058696810f10ec265848b070e041c52285bd198a09ec660844c80b7049c02a82d700b6021c0fd849318da09a2043c087024e016c02a85d105ae0ddc0e681d309260d7c265869302ca10ec2608caf0612060c28085a9086232e41328585077614140fe83c5049a2c620c1c30905ae0d7c26581f90ce209a42b181e908c20f8c1dd8505097a0d142a14165824e015416b805b0ba2124c13481ff02970fc42d74087824e016c02a85d105ae0ddc0e681d309260d7c2658c97057e) (ReplayFast.packedGroup 6 0x27d2082c1a700060ac4213842903be29f201ac1df14ea10ec220804102d629e45238507020a00d40d38a7c806b29d41e584b5094e0fbc4ff8073000206c401a410585060412158c46d08c60ec2082c43b08da118c4ff8287051a29f40008a6d0a2207ac17485e913c6288c08289e314ea11b42318a79076e0e943a14283887603641e58283008e17c453e81e1000202842888a2314ea09fc53680c301ae29e44f182bb14c90a0e1418a7c851f0dd4141ca610506197400041c981fa09f40e48287051e2efa156c2c10005034e069828705062e4a155c001050e27fa154c2f70ae23172153c5c318790a961528b111a060c6c1da866c854b0bf41808cbf06150a8e20f89e50aa6142a022c04500050a860d48002847b2bf411e8ab2822711c4236844102250a7e632828318690a765d9828718c90a5e288804b02fd0a566338287176905de0cf8002803f007c1438176852331a41418c3a841b2edc1478c3a840f132c21d84c1010d07265b5828316d105de1418b8e815f07fc1a3808783fe081c057816880c7072403180870d120834064406382ee018c1af805f02e1007e00f8ba0839301140e481a88487090c2758c8a8517068400d8678851321a447d828a850b103c31f4125881e2bea051c1250005005e02380a2801f003c00b428182ce000a094c475025109f616c87550e2203ac395426d8002045e13f8ae2822b008411782ee8227019c012410d991a08ba085ca9b05122b8a084c10d0baa042c0848b2c821b04340894087822a0a340434115810e0a3c5f440058c2a188417582ed000a1394136410b822a042c2ea411582160452087c19503bd04260878109164d0436086827c8227235408b8112842b08546c7427d821623540828ba884f7144466e427784ee20ca137c35704dd09de1a8898084e71444135427187d60fa428883c319b909be1a78824803309f400c426b84fa2d3a06ac27d01a9052613e814884d309f46e6405584fa0152008c01105e5000e00182f284cb2c2c179425d84fa33520b0c27d02c1096e13e85de84a309f46f2424f84fa1802126c27d0555092613e8714848f09f445741af84fa06ba121c27d1795049613e8124848309f4229423f84fa127211bc3f705e504b609682f2846b09f421c40db84fa036a066c0cd05e508ce13e857c845f09f46e2422984fa0a02111c27d04b5088613e8284843709f46bc421984fa12ca108c27d1949083613e8dce841709f46bf420984fa36aa103c27d0a7d081613e8c3283ff09f42a041fd84fa23fa0fdc27d145107e613e8a8883eb09f432f40c5818a0bca080c27d020107ce13e8dca83c309f46cb41cf84fa241a0e4c27d1b8d071613e88ea837b09f465841bb84fa1d4a0dcc27d05f106de13e85e48357151417941a785460bca0d2c29f05e5067613e821083330a5c1794193853a0bca0c7c29105e5061e13882f2830709f4105417f84fa08320bbc27d05bd05c613e82e082d309f4139416784fa09da0b2c54705e5057e0b88d92819f033c179415186d226ba0a3c34f0f4d03fe00180ff05e500be5bb8b75164600bc5bd40c998f20a345dc4011802203220a0c01107fd04ee0088384825b00441f141298022117203ec01100f902ae00880aa818b004406240d18022368a065c011113d031e00883ba813b00442dc408380221412012c0110049017e02f81a30d0605640098775090a01e416e87eb058e075441f80710a5e19ec423858f082a0eb432086390c8e19ac1e88577077a15542c884251b66138203cc1d506ed004e00982dd0139004e03c801300be1faa03cc013039e01e41af820703461a0c666837702b2367c3fb84ab027e05042e2819700be15540a787e30fc210243f2407986be35d4009820680bf000c1ab82f28027073c001822b013a017c065849b1a9201e40ce8b49032e08840bd80d1025a04ec094801100060bcc1478149018e020c0094129802204ec00182f300be032c0e7849b00f2065c6a4822b044206740bd8b4901a204b40a480c702520a1c0a3853b19b634b20a4c4ef1601051e59f8c0b0476306209dc00300be032c0e7849b00f2065c6a4822b04422d24068854f025b04b409d8b55045e2d1a09dc2450462313a096cb41182a08ec61840d181a2057a094cb25170a08ec5c540f788c611c40ce40cb8196000c2a78d750385032e0e180cb013a073c00182f31b3e04e404840cb8456073c00182f30196011c10c8dc7041206a2065c0030456017c0e7820d0a2203dc11180ca81ff21541a6898e81ef125432840cb8196313c640823f16a9032e065824f0476315a065cb61047a2cd2044cc390506319a041c24704662e52009c22b171e2ebc141822f0112004c5cb405f813a04fc098822b039e000c1798d9f00be020c04881a9000618440804083845602740e78003018633542b3824280bf027409f8d9f0252020c045813100060bcc2ef80cb0526017c2a68d7906de14e420185cd0949017e04e808b010604fc6cf80cb0936073c0948131000616a42d7847d13f2078402f81a7098a03fc07b405f893616bc23a846f0526020c045812d0952017a096c0110b52022c24d85af13f2078414983e90a96052c27e853b1b120bfa065c0030bbe04a409f813105e637842a085e30736032c2e6812d07da13146c585a8825b04c41d5412798720a2463a406386ae)) (q (ReplayFast.packedGroup 6 0x1c0de860f0006118c01cc30f007101ee002803508762a4c1ee846d08c60ee201ac005000e06f401a843b152607a42208011019e000c09b807f14fa325c0ef4035800a001c0de800308762a4c25a846f094e118c5fc83ed075e109c01a820f019900d60038005037a000c238849900f500ae00281bd000610ec54984b508da129c23181eb01e22fe41724007800a10ec5498517087e11b42378463017e00d412c802b0772109c1718111000d00d604d8005009e10ec54981e9096a110425380c501c200d413183af01020fb4053802481c3031404d800508762a4c0f48263096a110425383af010200441f640c5800a10ec5498517087e0f7406281110b262bac58a8575161903160028689006902fe002843b152611bc64b82bf0385026e21d8005152611b4231825304aa04dc1dc83dd0136015c001409b88760014549846d08c609541dc8427009e11bc04d8d4f02de30aa04dc43b000a2a4c236846304aa0ee4213802b00f7077c03d40078b26001a03dc43b000a2a4c236846307720f7453e407395a6293c5068ae70a66056a02ecad5135900e62d68c97135900d621d800104da0284082402b88da118c2148aac800f331c4d6400580f600e4002800100e62b8c0158afd0222000c00388d104962c3a003c02b000e11bc18984630b59001623784710056001c1868035065a01ec01c81110626012c0f4826715d6001457e81a700b900160158007061a00d401c811106260bf4237831d0006012c23180050b5a2bcc12588d0800b10ec220833f000a18a40b5818b067100d603d802b007204440018007061a12e425b80bf00020d2401a81a715c62bf457a833f01362c3a05fc07b005600e40888003000e0c340398ae315fa2bd405f81ef156502fe236846303ee0eda02ec46d08c60edc1d880bf00ba144c5384035806a00ac0038313061a00e4088807b018a099c109846d08c60edc278861c818b000c23784630b5a0384062829b11a1038623784630b5a12dc25c826706922b5c57c8aef15560cfc11c88c8818b12dc25c826706920236569864b067e176c40c407b88da118c1d883b7027e00ac01c811100060b9201cc46d08c601ec1db80c300f600e4046802d0bb20002046c02b000e2bf41868af515660c7c2378471065a0c4c2368463076e16b45878259047a22f203dc039000e01ec14b805780ae286a03dc46f08c600ac00383130b5a11b41db8039020a000418680350406023412a810f00ae04c403b4057851a2b8a01cc03508da118c1db83b102660362003c46d08c6001c1db402d850e286a003c007005604bc18784b9096e00b40618a4f15a6015c03981a700020d24506833f036200e202bc02b025e0c3c003802d01862b4c28a803503d212e4236846f08e2092412a8aa7065a192c10d8ae70a5a01dc04e8001067e0af448b402d800e04bc28a802d04322b8a016c007005a00040c78ae2805b00ac097800702220c3c0168a3b15c500e60018824805b12e425b82670692000c01d8af5067e2092003c02b025e0c3c17e81e9097212dc22082c7037e03140008349005a04f408b811100f60b1c09e81170006001c52c8a5514a60cfc04d400783d21ab40038af5000611b4237847108c60cfc01c8a3d013627ca01cc33f00061fcc30c86230b96079c01c809b00ae2aaa01ccaf9063e2aba003c00303d21ab4020844108da017401280e1160e2bcc51e837900720cfc003873a81c32bd4001846d08de11c4231833f0e76026c57b89f306f200e4003409b84962302003c1450136000c0f287f30c32188c00381e701c2038c18e887912fa089c07a413d84fe069a016c4b7097200ac097830f018a0d24000802d058e00d45088021020a0cfc049811102562302062c1bf005600b40978515006a11b423780c5143601dc039824904aa04c610d852c825f04c409780c500022bac13f81a7163904c6097803508da118c0c983b702620362062c03513bd01ee03d80c4825f11b423183b700562c740618aeb005a2882095c02d1426092c50b403b855e286a015c03b033206fc020802b03fa07ec06440bf897212d4220807b025602cc012402b887e10ec2378463005600ec0978003037e010401a843b08de118c09e8a57011e02342d68335042e203c4aa80bf0a3e27f209ec19915d6000c2368463037e0ec42378a7d027a169c6c1421794be0c1c58141bf88c611b41db419988da118c1db846d08c6073c12c83b1000604fc172403b88da118c1db88ef006a11b423183b10266036401d851b08d62c7201dc8ef15522c7201ac035096a11b4253846303320fbc1db80c3020a00ea0ccc2b107c200d4214846d08c60edc0cc85f104d9066654e8b1c821f11bc238832d142628345088a05063e0b4439b4105850e09fc50640cd8b5a26b201ac4b5094e04141f7843b087e00d45b7810f150900d608784b5094e04141f781a500e6000c158842708520e84236847108c603340cc89ad1a0a00d41db419988761104237816b02df0c4c69689ac821f000c1588427085211b4231816f021e0eda0b7c2b10852000c21384b5094e04141f781a5087e01cc21d816f16de2bac2e7835512ad05be00181dd03be07a425c84b50882033410b8025037e02ca082c1e9088211c4008810500fe126400181990326069c25c84b7087611046e0830d02220d245718afd02de) (q (ReplayFast.packedGroup 6 0x36246a58d53007e008c2d48a8d06d900f605c848500a100e605c8288803f034c2b4801e805b26c401685a8806b2adc64b89a50c8a267a016c9b10b1200a61aa8958804f15ac495402599460c0a00ccc971a76107c6578d8c801b0b4c3a54005801a00143a8806b0f69001600684e300e2001200bc51d0a620e9433286670c76174c63d80bb0051004e06c8002801f0d940018d77001e11a42cf85a30026005c04981070cee27841ee835f03ea00640e4850d098606dc0e2823317ae10d200cc0170006003c234809306be07d426184dd020e0dd4160401786be005c009800f08f211a41b280031aee021400c81bb040a03740f9840504fa026200cc003036a03641ba8726802f003c234801709861374009846f0006133c1af808706ea16fc0108c8d0229005e1af800f0006004c06c859f1aee005c0e98019004208140dd81690452081c193802680330dd400bc00f08d2004c2d1859f08f20d946bb867506ee13742708a93054e12a400b8259076e2d242188405140e19240b58024802f000c06c802c8027003c23485a30b3e000c6bb807903aa1a0c16e83a306be1384049801700260064016c101035100665418062802728fc2c682750a2a06d2007c00f00320754630809309d200b400180130a2a067a009c01903aa31840498079034635dc16e83630d06004c00784eb06be000c01a838f0a32036c120863704d100d6007801903aa318404984e9005a0a8200cc035001e13a4016801906ea05dc01a83750032003c274802d000600e40d44025804a000a01cc003007200ee43380d88073003c01a83750cea0d8c275835f000600046bb84cf01b2179c11184c305f6323401380ee806b006400784e9005a13ac1af80031aee133c1bb82ef004209b41b181d30a2a08bc28b822305f603643a68027098603bc646402d86be09d4001401986be000c0fa800f0a1a024c1c48c9710ce144428780031aee006401b8c5d049e088c1f0803d0549006600785110a1a024c1c484c310ce0d7c1b28d770032024c00184cf04460f6c14781af162212fc55a80ee8033003c28883750089003e0018019001e05240f481ed000609440da400f80261a0c007402b96da09fc5b5401986be000c267802d003201e41bb836303a6021401581f30b820084136811501b2130c646402b9aee171412684ab0b6603bc010811501b2088c17d8039004f37745eb4019800600b400c84c3004e00ac01a837501ae04ec26e402b8b8200aa01cc489195e0f7c07d402b8032009c0018001098600ac01684cf06ea3184001810d054100d664b85c506ea162c33a8b3a804f00ac001802d004e06d2016ccdd04d616d42e240278032130c0158365000635dc1ba8c6109be107c1f080fd04fa11fa00cc019012600ac04f80028033009c00c402b86be000c0f9824c804f000c12382dd01b10066015848906be000c6bb80270b8a0d8c2d9858d01de0064129813a804f0d7c1ba802680570dd41af800309ba138425585c5002e009e00181f3012606a2012c197146a051a00bc13901b1001e1f985730161001637a80050de60d7c1a786f0800b000c3794001800210ec23784630b5e0cd2000c00700020094002802708c611bc2d7809308c6041c07f4005834a144400284b508da0f8409c801704363432013c001004a001c28880d7034a12e42378471004e06e4196804d00560a0c091836a8057001c061802b1a9e010a013c025150a001c0d2813505c500960008007034a09bc1ba8001000e069448182aa800300040038025018600ac6a784a708c613744ff8a4713c629c40d8818d0ee1009600080070186069428881e9097212dc02388ef01ae088408980a706920c3c5424001800e0694288843f03d2000429a825d010500060038025008e1a2400381a50a2210ec25c84b7087e11bc2318001069200b41878026805b0a1c5104025800e030c0158d4f034a14440f4846d08de118c0bf82530a5a01dc1ba81d7004a04d40ef810701b100ae00380c308761104025802b005a11bc0d281f9061a118c0e285ad009612e425b861f026a036456d834904de219c07f402b800e012c061802b08761104016c0f702d500ae0f480070186012c0d2829704a600ac01681d7004b12e425a8024805b094c0d2846d08de01dc0f9852c805706940fc830d097212dc3448348804b02cc0894007800e10ec1cf8b1c800f2bd457e843b000a2cec58484b5094e001c1f7846f08e2009400085d9065a2acc18f802b0076207440d402b806a063a012caf50876001459d8b09096a129c1f784b9096e099c016833f0692000c07640078056064c02381e9097212dc220846d08e20d2400385d9014e13a401282190442019a015c193005600d60e28b1c805700ac000843b000a2cec01a8d4f16122bf452d8af5161e27d41d2818d067e1e8a01ac193153a0c640e7402b8326011c0f485d9014e09e410284e90432044a003c4b9096e02541a44005800a013c21d8a9308de118c00381bd000600d41ee807b0056083c2d6843b088205ac253819500b900ae002843b152607a400381bd087e00d4096804f05320284015860f0006145c237846300fe149c01c8001097212dc1a4808100e501fe00280070c1e00ac21d8035014206f425c82990002000c25b846f08e201fc1a4832d011a02060958df480ff11bc21d80051526) (ReplayFast.packedGroup 6 0x5c1ae803903d200a406389dd09a20762014c5150069009e000809307ca197428888ef0046005c1ae803903d2000c0ec822f014a277409484d1093616ac187809c8047000400184cb0032080c11780d9014a130c011804f020d008e01c80030002004406c80190406013464b80310ac6001a008c0110032080c1ba80010066132c129803903d2000c06c84c300761374011856308ce11a429680c7002d00461ba8259000200e400180170be208bc06c81ad00220d2401384c507ca00b40cb803e804f005c1ad8003000217c411781ad00220d240db80a906ea008c232847500a616bc4b0824317b1004600b800304b20dd401c85bb04f600fc0c5801080030004020401193ba055c3e04001806e0dd41298259000200e411580030996006433a8201005200442618867192e35cc02480af0ac6009c10587c30eb6270c03680430ad22d8a021cb4d050e2caa008c03706ea19d4014825304b208ac0018093008600446044043812600e4001804302c2012a021c03700720dd4000800300860144670852306ae2162028c03706ea024c0ae80028087024c265800309a602bc0ae40378072000c01b80410032010c64b820106ee01240e684a100571a2401583570e1900ae02882d1005603946ff40518e262244168802b01d237fa01cc35f002d00de049804306ee000c010894313ba1d6401b825505ea00e40b08ce11992148a01bc02103fe014401b826280a304241d3843702f23382021c003004207fc02b84cb015e0ddc26a81cd02c201441cd804280a302b41ce404f88c608d2026c155046500462b48b6519062edc0088c5880970a742b882948093130c4f0841f07821224574404380060d5c2c88c77051a2eda020c01706be000c1ab8856807f27743e0825b0b52071451a403b9a860a8a01bc061044a0082002c00301b200dc0078c97000900de01d8002804b003441b401d8a1a011200cc025003a124c33a80190295007600e803e8067024c1f0802f8986137a012c003005e08fc00c8025006601141ba8036806700bc2608003047e1224007805f06ea00ca012c02f03a6003c02f80030446009406c403380aa34041c5402f809200bc0198019000606740058257050100ce00785a9008500be00c80030092060c0ce8041041208440e98159039a003c02f80330096130c13884d7005e0ab4010825704f500be104821104e2101c1e5819d0082060c0b6825302961f0c3ad8859113a054c05b832b005d012e11580030422024c0108253004f0a540138569050e2eda019c00f0032000c10e85930b5200ca024c3750032000c024804b0092024c00183e10cba0aa2024c049001e017c001805505de002c12b81668093000c53980190006024c02483e10097011401b404980060aa400180458a76337200cc00f0032010e001803386a6259200cc52500320a4c00c850d01260e24433816d006600fe0078964803313a4007800300be010c06c84e7007e00642ae8045011202540934045800615cc2b483f3012a0a42021c4e7008500fe27380030a3200fc007805f0006012406c805515b60f7c14f85710111010e001803f865206d4007800319c215a4106403d8696260201cc189030900d601a8c78802f000c1ab834f002d00d613f8c6a805700ac1438bc6805b0c3458f40299526350c59d402796962e8c6338c63187e00462838010804700040864017905a20ac6bb882e80230e9400b400d935e00b4006874b1362124c1d1801102be110c3d88cf3111205d44d5815319ae129c216899f0996158c2228023005201a401a80b5017a050c10f802707022a4c22381910ca617e467a85a90b6222ac1228bda804f078c0328026806b06840d985f50cae1a1a014c1751929009e0ba8027115600d4014819118a208ec5ab403585ce2e6411d8b2a80530f3c6428c5516ba06941188c36804f2f445e783cf16e5008e0d084c901be006c67a40119362124c006874b0746267c01689ab132e0e0c00887f7084a03cc3d884d91112111c25486530bf233d406f860a802300b44d589b1092600343a583a3133e0e0c20a8483134a0f4c1df83970751003600687b11362124c008899f192e27844cb80271349004601689ab001a1ec40a98419007900364d8849300521b6c0068011038e343c39e84c300f900464d88493005a26ac0148c6d0bae1b6c44481a10046265c20d84830022053c0b180390726267c26189e1134a0d5c01a865b1a5a25cc2ca819a806b039c0658449078606ac329865907de117c2f080b50ade0462008c02d135622240118997090626c4249801100d200fc4d289e1006a267a01fc41b01ce046c2b7856907f2104a008c9b1001a36444448023132e106c249802d135600a463686db1a7e334c0b9817b1a3e032c2c18035133e27841e189a5030204440968011046e061c4f440358172105a011c00d136200fc04785ec801b040c4d8849311a6003401181f11112010c4cb8c97006a267c2548645134a32642118399023e0b9468440438206003401689ab1362124c241806f023a010a011c10311a6003436d802d135600a44d88493029e058c0118889007e265c241806f0072010e4cf89e1134a0a146988412807f053c4d88493192e267c20689a507ea108c1cc81950771008e24981c71a1e05f439e81c11b0202ac25580590926071c0f881c11b02)))) (q (q (ReplayFast.packedGroup 5 0x26c400385dd110d004600081031252004400484c31a86360c68b80050aae10443d74011800220d41168928801f00044d1400b800226b2003c001000635dc41a8351000d0026000899c800f0da400089811aee260a002c001000600946bb8994800700044d680030b52161c0034003800a0d4c00140058b5200140058165000f00044d78599001e0024655892702a225bc00386d5110a0d5400185830b1203444d389a101d6016c2fd8c9f0d0e37bc3d6400f800200444d7400b801e002a008c36704ed002e00089af0b321b5400585830b0e00240a88cab03ba0054068825f1779003e0008005019e002c1328011084209dc00088cf001e26ba008c001000a033c0058265119e26bc36a801104ee003e0a8892706ce25bc0008007110a268464880eb0bfe186c10a400b800e0d540014005800226bc4d68005076616644cd800b000e00241b481db06aa29fc00187ad110a33a414589a6800b00044d789ad093600241b481db000226b424b80050b9a10bc0074005800226b44d780090daa16646558559000a156c06585a88023161c2c180d11b0e12ec0a0400f8022301a002c001135e003c1b3896f000a000a008c001135e26b42cc829304c1003e000803d0005001600089ad091a126c002400b800209dc000899b000226bc1b3896f135a1664655892706d2126c36a80070016255c69485870b06034444286171341002e1aa80068013000413b4007800220ca002c001134e1c843d6400392ae00060208001001e017a000c041000a000400182ef06ea00140008177000700040028003000e03640488005000e000400180d906ea0e2a003c4cb000a000426180070996000c1ba80af08c61372003c003021602ba002c0010006024c00280410032219c003853b003a01140b3831b07123772003c003001e00040038535003d001e12e855f003d0016020809300020f841f280030032219c6ab8caf156a088c588400180220dd400480050002005c34480030b5214540bf800b002614f400340178002028c00240098082005c00280010006144406a817f001600241398093014600440e6807501f20dd40154017800a0004051801106ea0082002c011000600040e181d3000a070c0018001037a08cc01180170042082c16040238002000c0de81c3046600443448375000603240018515147e05fc0058012802f0dd4008401385020082008c003000205c41bb4005848e14541e480050026325c04b8b66800300441bb80010006005c052822e802f00042f880270046005c1ae835b002200040238039000600a41a481b70b521d6c4a28899059203940f08bcc8053000c01380110046) (ReplayFast.packedGroup 3 0x221a00ac001001a003c494861710690046000800d001e24a43128004801b00040038749001610940088835001a221c0d084c91b3e1ebc00a80090036000433c8834802b109426183c1018219dc233840101be048467a83e90a1217ea008c00113520004003874900161094657400d8002001c3a480f31359001e0018001106a00340008011000e221a008c001106a24a4008800f045a00242ab80150342325c0028bad0c560072008c001125220d400c888700221774004401d93060d9c4b840118002040c00884730033000400bc835000e003200ac41908360024009cc97000900460008929106a004400780c10012)) (q (ReplayFast.packedGroup 2 0x1d2400a800b0026221c0e58553135200bc0048011002a000400580070e92004c6798886802700043d7800d001e24a441a801306620022009c001125220d43d7800d001e1a442ff864f01d6002c0928012802b00040038749002a07440014015800600044b880070e92154c6ba89a900120044045801508f6) (q (ReplayFast.packedGroup 1 0x92002c001000a005c4434005800200340078929106a068400480070e92002c2168005029a0cea004c001001226c4000883506ce18c2004c001000e) (ReplayFast.packedGroup 0 0x140018d770002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18733 : (runProg 6 (evenMask 217) (s18733,get4 s18733 0) p18733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6279 := (m.poolC false [15, 53] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h30 h56 h62 h64 h78 h87 h92 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u64 (R u62 (R u30 Z3162 30) 62) 64)
  have u58 := (R u64 (R u62 (R u30 Z3171 30) 62) 64)
  have u54 := (R u64 (R u62 (R u30 Z3173 30) 62) 64)
  have u46 := (R u64 (R u62 (R u30 Z3174 30) 62) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s18733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5108 u78 78) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,(R Z6040 u16 16),Z923,Z923⟩,⟨Z2044,(R (R (R Z7358 u16 16) u54 54) u92 92),Z2044,Z2044⟩,Z3488⟩,⟨⟨Z177,(R Z5267 u63 63),Z177,Z177⟩,⟨Z1098,(R (R Z6280 u16 16) u54 54),Z1098,Z1098⟩,⟨Z2242,(R (R (R Z7759 u54 54) u92 92) u116 116),Z2242,Z2242⟩,(R Z4048 u63 63)⟩,⟨⟨(R Z352 u87 87),(R Z5480 u63 63),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1312 30),(R Z6560 u92 92),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u113 Z2519 113),(R (R Z4758 u32 32) u78 78)⟩,⟨⟨(R u107 Z548 107),(R (R Z5712 u32 32) u48 48),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1731,(R Z6920 u16 16),Z1731,Z1731⟩,Z2975,Z4940⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5135 u60 60) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z983 u87 87),(R Z6094 u58 58),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2079,Z7420,Z2079,Z2079⟩,Z3553⟩,⟨⟨(R u1 Z206 1),(R Z5317 u32 32),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1137,Z6340,Z1137,Z1137⟩,(R u45 Z2310 45),(R Z4252 u63 63)⟩,⟨⟨Z381,(R (R Z5539 u60 60) u87 87),Z381,Z381⟩,⟨(R Z1385 u31 31),Z6713,(R Z1385 u31 31),(R Z1385 u31 31)⟩,(R u49 Z2591 49),Z4802⟩,⟨⟨(R u45 Z622 45),(R (R Z5769 u32 32) u48 48),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1837,(R Z6966 u116 116),Z1837,Z1837⟩,(R u107 Z3041 107),(R Z5001 u63 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5166 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1000,(R Z6156 u54 54),Z1000,Z1000⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7502 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3653⟩,⟨⟨Z270,(R Z5363 u32 32),Z270,Z270⟩,⟨Z1167,(R Z6412 u92 92),Z1167,Z1167⟩,(R u109 Z2356 109),(R Z4512 u63 63)⟩,⟨⟨Z399,(R (R Z5576 u63 63) u87 87),Z399,Z399⟩,⟨(R u95 Z1503 95),(R Z6789 u54 54),(R u95 Z1503 95),(R u95 Z1503 95)⟩,(R u113 Z2726 113),(R Z4856 u60 60)⟩,⟨⟨Z772,(R (R Z5810 u48 48) u63 63),Z772,Z772⟩,⟨(R u109 Z1918 109),(R Z7078 u54 54),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u95 Z3252 95),(R (R Z5050 u48 48) u63 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5205 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z6234 u16 16),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R u43 Z2225 43),(R Z7576 u58 58),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3735⟩,⟨⟨Z305,(R Z5402 u63 63),Z305,Z305⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z6476 u116 116),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,(R Z2486 u128 128),(R Z4640 u60 60)⟩,⟨⟨Z495,(R (R Z5644 u48 48) u60 60),Z495,Z495⟩,⟨(R u95 Z1604 95),(R (R Z6874 u54 54) u116 116),(R u95 Z1604 95),(R u95 Z1604 95)⟩,(R (R Z2836 u87 87) u120 120),(R Z4906 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5960,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1985,(R Z7228 u92 92),Z1985,Z1985⟩,Z3395,(R Z5079 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5114 u63 63) u78 78) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,Z6050,Z930,Z930⟩,⟨Z2050,(R (R (R Z7388 u16 16) u54 54) u116 116),Z2050,Z2050⟩,Z3495⟩,⟨⟨Z184,(R (R Z5276 u32 32) u63 63),Z184,Z184⟩,⟨(R u30 Z1106 30),Z6296,(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R u107 Z2269 107),(R Z4124 u78 78)⟩,⟨⟨Z357,(R Z5493 u63 63),Z357,Z357⟩,⟨Z1321,(R Z6638 u54 54),Z1321,Z1321⟩,(R u49 Z2526 49),(R (R Z4763 u48 48) u78 78)⟩,⟨⟨Z559,(R Z5729 u60 60),Z559,Z559⟩,⟨Z1774,Z6934,Z1774,Z1774⟩,Z2988,Z4945⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5142 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z988 u87 87),Z6112,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2088,(R Z7430 u54 54),Z2088,Z2088⟩,Z3581⟩,⟨⟨(R u65 Z227 65),(R Z5329 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u94 94),Z6356,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u109 Z2315 109),(R Z4400 u87 87)⟩,⟨⟨Z385,(R (R (R Z5548 u32 32) u60 60) u87 87),Z385,Z385⟩,⟨(R u95 Z1403 95),Z6725,(R u95 Z1403 95),(R u95 Z1403 95)⟩,(R u113 Z2616 113),(R (R Z4821 u48 48) u87 87)⟩,⟨⟨(R u109 Z659 109),(R (R Z5776 u32 32) u60 60),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1858,Z6976,Z1858,Z1858⟩,(R (R (R Z3100 u92 92) u116 116) u128 128),(R Z5011 u63 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5172 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,Z6174,Z1006,Z1006⟩,⟨(R (R Z2178 u46 46) u58 58),(R Z7518 u54 54),(R (R Z2178 u46 46) u58 58),(R (R Z2178 u46 46) u58 58)⟩,Z3675⟩,⟨⟨Z283,(R Z5370 u60 60),Z283,Z283⟩,⟨Z1204,(R Z6434 u54 54),Z1204,Z1204⟩,(R u45 (R u43 Z2395 43) 45),(R Z4544 u60 60)⟩,⟨⟨(R u65 Z437 65),Z5599,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1517 u94 94),Z6812,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R (R Z2781 u120 120) u126 126),(R (R Z4865 u32 32) u60 60)⟩,⟨⟨Z811,(R Z5823 u48 48),Z811,Z811⟩,⟨Z1939,(R Z7103 u54 54),Z1939,Z1939⟩,Z3321,(R Z5060 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5221 u63 63),Z141,Z141⟩,⟨Z1063,(R Z6242 u16 16),Z1063,Z1063⟩,⟨(R u107 Z2229 107),(R Z7627 u54 54),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3823⟩,⟨⟨Z310,(R (R Z5421 u32 32) u87 87),Z310,Z310⟩,⟨Z1255,Z6484,Z1255,Z1255⟩,(R u113 Z2507 113),(R (R Z4708 u48 48) u63 63)⟩,⟨⟨(R Z506 u78 78),(R Z5658 u48 48),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u95 Z1614 95),Z6886,(R u95 Z1614 95),(R u95 Z1614 95)⟩,(R u64 (R u56 Z2845 56) 64),(R Z4910 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5984,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1991,(R Z7295 u16 16),Z1991,Z1991⟩,Z3418,(R (R Z5085 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5118 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,Z6058,Z934,Z934⟩,⟨Z2056,Z7405,Z2056,Z2056⟩,Z3503⟩,⟨⟨Z188,(R Z5297 u63 63),Z188,Z188⟩,⟨Z1122,(R Z6310 u92 92),Z1122,Z1122⟩,(R u107 Z2273 107),(R Z4160 u78 78)⟩,⟨⟨Z365,(R Z5510 u87 87),Z365,Z365⟩,⟨Z1343,(R (R Z6676 u54 54) u116 116),Z1343,Z1343⟩,(R u113 Z2555 113),(R Z4781 u60 60)⟩,⟨⟨(R Z588 u16 16),(R (R Z5746 u48 48) u63 63),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1780,(R Z6942 u54 54),Z1780,Z1780⟩,Z2996,(R Z4965 u63 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5151 u32 32) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z992,Z6120,Z992,Z992⟩,⟨(R Z2098 u120 120),(R (R Z7449 u54 54) u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3598⟩,⟨⟨(R u65 Z239 65),(R (R Z5337 u60 60) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1151,(R Z6384 u116 116),Z1151,Z1151⟩,(R u109 Z2320 109),(R (R Z4420 u63 63) u87 87)⟩,⟨⟨Z391,(R (R Z5556 u60 60) u87 87),Z391,Z391⟩,⟨Z1416,Z6757,Z1416,Z1416⟩,(R Z2652 u60 60),(R Z4828 u32 32)⟩,⟨⟨(R u30 Z688 30),(R (R (R Z5787 u32 32) u60 60) u63 63),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1884 u116 116),(R Z7018 u54 54),(R Z1884 u116 116),(R Z1884 u116 116)⟩,(R (R (R Z3104 u92 92) u116 116) u128 128),(R (R Z5020 u32 32) u63 63)⟩⟩,⟨⟨⟨Z88,(R (R Z5180 u60 60) u78 78),Z88,Z88⟩,⟨Z1014,Z6188,Z1014,Z1014⟩,⟨Z2203,Z7549,Z2203,Z2203⟩,Z3688⟩,⟨⟨Z292,(R (R Z5379 u32 32) u60 60),Z292,Z292⟩,⟨(R u56 Z1217 56),(R Z6442 u58 58),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u109 (R u107 Z2421 107) 109),(R Z4564 u32 32)⟩,⟨⟨Z471,(R Z5605 u60 60),Z471,Z471⟩,⟨(R u62 (R u30 Z1529 30) 62),Z6833,(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,(R Z2785 u126 126),(R Z4875 u63 63)⟩,⟨⟨Z821,(R (R Z5836 u60 60) u63 63),Z821,Z821⟩,⟨(R (R Z1964 u46 46) u54 54),Z7160,(R (R Z1964 u46 46) u54 54),(R (R Z1964 u46 46) u54 54)⟩,Z3351,(R (R Z5068 u48 48) u78 78)⟩⟩,⟨⟨⟨Z161,Z5236,Z161,Z161⟩,⟨Z1077,(R (R Z6254 u16 16) u92 92),Z1077,Z1077⟩,⟨(R u107 Z2234 107),(R (R Z7647 u92 92) u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3861⟩,⟨⟨Z328,(R Z5451 u60 60),Z328,Z328⟩,⟨Z1281,(R Z6496 u92 92),Z1281,Z1281⟩,(R u113 Z2511 113),Z4740⟩,⟨⟨(R Z511 u78 78),(R (R Z5669 u32 32) u60 60),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u95 (R Z1623 u87 87) 95),(R Z6897 u54 54),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,(R u64 (R u56 Z2857 56) 64),(R (R Z4916 u48 48) u78 78)⟩,⟨⟨Z883,(R Z6010 u116 116),Z883,Z883⟩,⟨Z1995,(R (R Z7310 u16 16) u92 92),Z1995,Z1995⟩,Z3451,(R Z5091 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5127 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R Z6084 u116 116),Z958,Z958⟩,⟨(R u56 Z2065 56),(R Z7413 u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3521⟩,⟨⟨Z193,(R (R Z5304 u48 48) u60 60),Z193,Z193⟩,⟨Z1128,(R Z6332 u116 116),Z1128,Z1128⟩,(R u107 Z2277 107),(R (R Z4188 u63 63) u78 78)⟩,⟨⟨(R Z377 u16 16),(R (R Z5529 u60 60) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z6690 u54 54),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R Z2574 u116 116),Z4790⟩,⟨⟨(R Z614 u92 92),(R Z5762 u32 32),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u107 Z1815 107),Z6956,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u107 Z3031 107),Z4980⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5159 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z996,(R Z6130 u92 92),Z996,Z996⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7479 u54 54) u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3620⟩,⟨⟨Z262,Z5352,Z262,Z262⟩,⟨Z1158,Z6402,Z1158,Z1158⟩,(R u109 Z2324 109),(R Z4432 u32 32)⟩,⟨⟨Z395,(R (R Z5569 u60 60) u87 87),Z395,Z395⟩,⟨(R (R Z1436 u32 32) u60 60),(R (R Z6769 u16 16) u92 92),(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,(R u113 Z2713 113),(R Z4848 u63 63)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5797 u48 48),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1888 u116 116),(R (R Z7032 u54 54) u58 58),(R Z1888 u116 116),(R Z1888 u116 116)⟩,(R u109 Z3150 109),(R Z5035 u63 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5191 u60 60) u63 63) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,(R Z6214 u116 116),Z1027,Z1027⟩,⟨(R u43 Z2214 43),(R Z7561 u54 54),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3712⟩,⟨⟨(R Z297 u78 78),Z5391,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1239,(R Z6456 u92 92),Z1239,Z1239⟩,(R Z2482 u128 128),(R (R Z4580 u32 32) u60 60)⟩,⟨⟨Z480,(R (R Z5616 u32 32) u63 63),Z480,Z480⟩,⟨(R (R u30 Z1540 30) u32 32),(R Z6869 u116 116),(R (R u30 Z1540 30) u32 32),(R (R u30 Z1540 30) u32 32)⟩,Z2827,(R (R Z4897 u48 48) u63 63)⟩,⟨⟨(R Z825 u78 78),(R (R Z5856 u48 48) u63 63),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1975,(R (R Z7186 u16 16) u58 58),Z1975,Z1975⟩,Z3378,(R (R Z5074 u78 78) u87 87)⟩⟩,⟨⟨⟨Z172,(R Z5258 u32 32),Z172,Z172⟩,⟨Z1093,(R (R Z6274 u16 16) u116 116),Z1093,Z1093⟩,⟨(R u107 Z2238 107),(R (R Z7683 u54 54) u58 58),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3881⟩,⟨⟨Z348,(R (R Z5468 u32 32) u48 48),Z348,Z348⟩,⟨Z1305,(R (R Z6550 u92 92) u116 116),Z1305,Z1305⟩,(R u113 Z2515 113),(R (R Z4754 u78 78) u87 87)⟩,⟨⟨(R u43 Z531 43),(R Z5708 u32 32),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6911,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2921 113),Z4926⟩,⟨⟨Z907,Z6020,Z907,Z907⟩,⟨Z2020,(R (R Z7328 u16 16) u54 54),Z2020,Z2020⟩,Z3460,(R (R Z5102 u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5109 u78 78) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z924,Z6044,Z924,Z924⟩,⟨Z2046,(R (R (R Z7360 u16 16) u58 58) u92 92),Z2046,Z2046⟩,Z3489⟩,⟨⟨Z178,(R Z5270 u32 32),Z178,Z178⟩,⟨(R u30 Z1100 30),(R Z6284 u16 16),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u43 Z2244 43),(R Z7827 u54 54),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z4052 u78 78)⟩,⟨⟨Z353,(R Z5485 u60 60),Z353,Z353⟩,⟨(R u30 Z1313 30),(R (R Z6562 u58 58) u92 92),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u113 Z2520 113),(R Z4759 u78 78)⟩,⟨⟨(R u107 Z554 107),(R (R Z5714 u32 32) u60 60),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1742,(R (R Z6928 u16 16) u54 54),Z1742,Z1742⟩,Z2976,Z4941⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5137 u63 63) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z984 u87 87),(R Z6106 u16 16),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2080,(R Z7424 u92 92),Z2080,Z2080⟩,Z3557⟩,⟨⟨(R u65 Z221 65),(R Z5326 u63 63),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,Z6350,Z1140,Z1140⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z4370 u87 87)⟩,⟨⟨Z382,(R (R Z5541 u63 63) u87 87),Z382,Z382⟩,⟨(R Z1386 u31 31),Z6714,(R Z1386 u31 31),(R Z1386 u31 31)⟩,(R u113 Z2612 113),(R Z4810 u60 60)⟩,⟨⟨(R u45 Z628 45),(R (R Z5771 u32 32) u60 60),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1850,(R Z6967 u54 54),Z1850,Z1850⟩,(R u107 Z3044 107),Z5003⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5167 u48 48) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,Z6158,Z1002,Z1002⟩,⟨Z2155,Z7506,Z2155,Z2155⟩,Z3654⟩,⟨⟨Z272,Z5365,Z272,Z272⟩,⟨(R Z1169 u31 31),Z6422,(R Z1169 u31 31),(R Z1169 u31 31)⟩,(R u109 Z2357 109),(R Z4516 u32 32)⟩,⟨⟨Z402,(R (R (R Z5580 u48 48) u63 63) u87 87),Z402,Z402⟩,⟨(R u95 Z1504 95),Z6794,(R u95 Z1504 95),(R u95 Z1504 95)⟩,Z2731,(R Z4859 u32 32)⟩,⟨⟨Z808,(R (R Z5815 u60 60) u63 63),Z808,Z808⟩,⟨(R u109 Z1924 109),Z7083,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u95 Z3255 95),(R (R Z5055 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5207 u63 63),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1040 u92 92) u116 116),(R Z6236 u16 16),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨(R u107 Z2226 107),(R Z7614 u54 54),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3756⟩,⟨⟨Z307,(R (R Z5411 u48 48) u63 63),Z307,Z307⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z6478 u54 54),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,(R u49 Z2496 49),(R Z4648 u63 63)⟩,⟨⟨Z499,(R (R Z5646 u48 48) u63 63),Z499,Z499⟩,⟨(R u95 Z1605 95),(R (R Z6876 u58 58) u116 116),(R u95 Z1605 95),(R u95 Z1605 95)⟩,(R (R Z2837 u87 87) u120 120),(R (R Z4907 u78 78) u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5966 u16 16),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1988,(R (R Z7255 u58 58) u92 92),Z1988,Z1988⟩,Z3399,(R Z5080 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5115 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z931,Z6052,Z931,Z931⟩,⟨(R u56 Z2052 56),Z7398,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3498⟩,⟨⟨Z185,Z5279,Z185,Z185⟩,⟨Z1107,Z6298,Z1107,Z1107⟩,(R u107 Z2270 107),(R Z4138 u78 78)⟩,⟨⟨Z359,(R Z5498 u63 63),Z359,Z359⟩,⟨(R u30 Z1324 30),Z6664,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u49 Z2532 49),(R (R Z4765 u60 60) u78 78)⟩,⟨⟨Z565,(R Z5738 u48 48),Z565,Z565⟩,⟨Z1775,(R Z6936 u92 92),Z1775,Z1775⟩,Z2992,(R Z4949 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5143 u48 48) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z6114,Z989,Z989⟩,⟨Z2090,(R Z7442 u58 58),Z2090,Z2090⟩,Z3582⟩,⟨⟨(R u65 Z231 65),(R (R Z5330 u32 32) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1146 u94 94),(R Z6362 u92 92),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u109 Z2316 109),(R (R Z4402 u48 48) u87 87)⟩,⟨⟨Z386,(R (R (R Z5550 u32 32) u63 63) u87 87),Z386,Z386⟩,⟨(R u95 Z1404 95),Z6728,(R u95 Z1404 95),(R u95 Z1404 95)⟩,(R u113 Z2617 113),(R (R Z4823 u60 60) u87 87)⟩,⟨⟨(R u109 Z660 109),(R (R Z5778 u32 32) u63 63),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1862,(R Z6978 u54 54),Z1862,Z1862⟩,(R (R Z3101 u92 92) u128 128),(R Z5015 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5175 u60 60) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1007,Z6178,Z1007,Z1007⟩,⟨Z2197,(R Z7525 u92 92),Z2197,Z2197⟩,Z3680⟩,⟨⟨Z285,(R Z5372 u63 63),Z285,Z285⟩,⟨Z1207,(R Z6436 u54 54),Z1207,Z1207⟩,(R u109 (R u107 Z2409 107) 109),(R Z4552 u63 63)⟩,⟨⟨(R u65 Z440 65),Z5600,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R Z6814 u54 54),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4867 u32 32) u63 63)⟩,⟨⟨Z812,(R Z5825 u60 60),Z812,Z812⟩,⟨Z1943,Z7112,Z1943,Z1943⟩,Z3322,(R Z5061 u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z5225 u32 32) u87 87),Z158,Z158⟩,⟨Z1065,(R Z6244 u16 16),Z1065,Z1065⟩,⟨(R u107 Z2230 107),(R (R Z7628 u54 54) u58 58),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3828⟩,⟨⟨Z320,(R (R Z5430 u63 63) u87 87),Z320,Z320⟩,⟨Z1275,(R Z6486 u58 58),Z1275,Z1275⟩,(R u113 Z2508 113),(R (R Z4728 u60 60) u63 63)⟩,⟨⟨(R Z507 u78 78),(R Z5660 u60 60),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u95 (R Z1619 u87 87) 95),Z6888,(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,(R u56 Z2846 56),(R (R Z4911 u32 32) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1992,(R (R Z7297 u16 16) u92 92),Z1992,Z1992⟩,Z3432,(R (R Z5087 u63 63) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5122 u48 48) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,(R Z6062 u92 92),Z936,Z936⟩,⟨(R u56 Z2059 56),(R Z7406 u116 116),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3510⟩,⟨⟨Z189,(R Z5298 u48 48),Z189,Z189⟩,⟨Z1124,(R Z6312 u92 92),Z1124,Z1124⟩,(R u107 Z2274 107),(R Z4164 u78 78)⟩,⟨⟨Z366,(R (R Z5518 u60 60) u87 87),Z366,Z366⟩,⟨Z1353,(R Z6680 u116 116),Z1353,Z1353⟩,(R u113 Z2556 113),(R Z4783 u63 63)⟩,⟨⟨(R Z590 u16 16),(R (R Z5751 u60 60) u63 63),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1781,Z6943,Z1781,Z1781⟩,(R Z2997 u126 126),(R Z4968 u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5152 u32 32) u48 48) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z993,Z6122,Z993,Z993⟩,⟨(R Z2099 u120 120),(R (R Z7451 u58 58) u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3601⟩,⟨⟨Z244,(R (R Z5339 u63 63) u87 87),Z244,Z244⟩,⟨Z1152,(R Z6386 u54 54),Z1152,Z1152⟩,(R u109 Z2321 109),Z4422⟩,⟨⟨Z392,(R (R Z5558 u63 63) u87 87),Z392,Z392⟩,⟨Z1421,Z6758,Z1421,Z1421⟩,(R u49 Z2694 49),(R Z4835 u60 60)⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5789,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1885,(R Z7023 u54 54),Z1885,Z1885⟩,(R u109 Z3143 109),Z5021⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5182 u63 63) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,Z6190,Z1016,Z1016⟩,⟨Z2204,(R Z7552 u116 116),Z2204,Z2204⟩,Z3707⟩,⟨⟨(R Z294 u78 78),(R (R Z5381 u32 32) u63 63),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u56 Z1220 56),Z6450,(R u56 Z1220 56),(R u56 Z1220 56)⟩,Z2472,(R Z4568 u32 32)⟩,⟨⟨Z472,(R Z5607 u63 63),Z472,Z472⟩,⟨(R u62 (R u30 Z1537 30) 62),(R Z6842 u92 92),(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,(R (R Z2786 u120 120) u126 126),Z4876⟩,⟨⟨Z822,(R Z5842 u63 63),Z822,Z822⟩,⟨(R (R Z1967 u46 46) u54 54),(R Z7167 u54 54),(R (R Z1967 u46 46) u54 54),(R (R Z1967 u46 46) u54 54)⟩,Z3357,(R (R Z5070 u60 60) u78 78)⟩⟩,⟨⟨⟨Z162,(R Z5244 u60 60),Z162,Z162⟩,⟨(R Z1089 u87 87),(R (R Z6256 u16 16) u92 92),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z2235 107),(R Z7673 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3866⟩,⟨⟨Z335,Z5458,Z335,Z335⟩,⟨Z1283,(R Z6514 u116 116),Z1283,Z1283⟩,(R u113 Z2512 113),(R Z4741 u32 32)⟩,⟨⟨Z512,(R (R Z5671 u32 32) u63 63),Z512,Z512⟩,⟨(R u95 (R Z1624 u87 87) 95),Z6898,(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,(R u64 (R u56 Z2858 56) 64),(R (R Z4918 u60 60) u78 78)⟩,⟨⟨Z904,(R Z6012 u116 116),Z904,Z904⟩,⟨Z2008,(R (R Z7315 u16 16) u116 116),Z2008,Z2008⟩,Z3452,(R (R Z5097 u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5129 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z959,(R Z6086 u54 54),Z959,Z959⟩,⟨(R u56 Z2068 56),Z7417,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3540⟩,⟨⟨Z194,(R (R Z5306 u48 48) u63 63),Z194,Z194⟩,⟨Z1131,(R Z6334 u54 54),Z1131,Z1131⟩,(R u107 Z2278 107),Z4202⟩,⟨⟨(R Z378 u16 16),(R (R Z5531 u63 63) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z6692 u54 54),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,Z2575,(R Z4794 u48 48)⟩,⟨⟨(R Z615 u92 92),(R (R Z5763 u32 32) u48 48),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1827 107),Z6959,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u107 Z3033 107),(R Z4981 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5160 u48 48) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,(R Z6132 u92 92),Z997,Z997⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7483 u54 54),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3633⟩,⟨⟨Z263,(R Z5353 u32 32),Z263,Z263⟩,⟨Z1160,Z6404,Z1160,Z1160⟩,(R u109 Z2325 109),(R Z4450 u48 48)⟩,⟨⟨Z396,(R (R Z5571 u63 63) u87 87),Z396,Z396⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z6773 u16 16),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,(R u113 Z2714 113),(R Z4849 u32 32)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5802 u48 48),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1889 u116 116),(R Z7037 u16 16),(R Z1889 u116 116),(R Z1889 u116 116)⟩,(R u109 Z3151 109),(R Z5042 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5194 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1036 u92 92),(R Z6218 u54 54),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u43 Z2216 43),Z7572,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3715⟩,⟨⟨(R Z298 u78 78),(R Z5394 u60 60),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1241,Z6466,Z1241,Z1241⟩,Z2483,(R (R Z4586 u32 32) u63 63)⟩,⟨⟨Z484,(R Z5622 u60 60),Z484,Z484⟩,⟨(R u95 Z1599 95),(R Z6870 u54 54),(R u95 Z1599 95),(R u95 Z1599 95)⟩,Z2830,(R (R Z4902 u60 60) u63 63)⟩,⟨⟨(R Z826 u78 78),(R (R Z5861 u60 60) u63 63),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1979,Z7199,Z1979,Z1979⟩,Z3382,(R Z5076 u78 78)⟩⟩,⟨⟨⟨Z174,Z5262,Z174,Z174⟩,⟨(R Z1094 u87 87),(R (R Z6276 u16 16) u116 116),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z2239 107),(R Z7691 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3980 u78 78)⟩,⟨⟨(R Z349 u87 87),(R (R Z5470 u32 32) u60 60),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1306,(R (R Z6552 u92 92) u116 116),Z1306,Z1306⟩,(R u113 Z2516 113),(R Z4755 u78 78)⟩,⟨⟨(R u107 Z542 107),(R Z5709 u32 32),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6912 u116 116),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2924 113),Z4928⟩,⟨⟨Z920,Z6032,Z920,Z920⟩,⟨Z2021,(R (R Z7330 u16 16) u58 58),Z2021,Z2021⟩,Z3462,(R (R Z5103 u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5110 u48 48) u78 78) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z6046,Z926,Z926⟩,⟨Z2048,(R (R Z7379 u16 16) u54 54),Z2048,Z2048⟩,Z3491⟩,⟨⟨Z181,(R (R Z5272 u32 32) u48 48),Z181,Z181⟩,⟨Z1101,(R (R Z6286 u16 16) u58 58),Z1101,Z1101⟩,⟨(R u43 Z2246 43),(R Z7837 u54 54),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z4084 u32 32)⟩,⟨⟨Z354,(R Z5487 u63 63),Z354,Z354⟩,⟨(R u30 Z1318 30),(R (R Z6564 u58 58) u92 92),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u113 Z2521 113),(R Z4761 u78 78)⟩,⟨⟨(R u107 Z557 107),(R Z5720 u48 48),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1754,Z6932,Z1754,Z1754⟩,Z2986,Z4943⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5138 u32 32) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z985 u87 87),(R Z6108 u16 16),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2084,Z7428,Z2084,Z2084⟩,Z3560⟩,⟨⟨(R u65 Z225 65),(R Z5327 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1142 u94 94),Z6352,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u109 Z2313 109),(R Z4380 u87 87)⟩,⟨⟨Z383,(R (R Z5544 u32 32) u87 87),Z383,Z383⟩,⟨(R u95 Z1397 95),Z6716,(R u95 Z1397 95),(R u95 Z1397 95)⟩,(R u113 Z2613 113),(R Z4812 u63 63)⟩,⟨⟨(R u45 Z634 45),(R (R Z5773 u32 32) u63 63),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1853,Z6968,Z1853,Z1853⟩,Z3047,(R Z5007 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5169 u60 60) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,Z6160,Z1003,Z1003⟩,⟨(R (R Z2176 u46 46) u58 58),(R Z7507 u116 116),(R (R Z2176 u46 46) u58 58),(R (R Z2176 u46 46) u58 58)⟩,Z3671⟩,⟨⟨Z276,Z5367,Z276,Z276⟩,⟨(R Z1173 u31 31),Z6426,(R Z1173 u31 31),(R Z1173 u31 31)⟩,(R u109 Z2360 109),Z4528⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5585 u60 60) u63 63) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u95 Z1506 95),Z6800,(R u95 Z1506 95),(R u95 Z1506 95)⟩,Z2770,(R Z4861 u32 32)⟩,⟨⟨Z809,Z5817,Z809,Z809⟩,⟨(R u109 Z1930 109),(R Z7091 u54 54),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z3258 u128 128),(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5211,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z6238 u16 16),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨(R u107 Z2227 107),(R Z7619 u54 54),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3794⟩,⟨⟨Z308,(R (R Z5416 u60 60) u63 63),Z308,Z308⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z6480 u54 54),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,(R u49 Z2499 49),(R Z4672 u63 63)⟩,⟨⟨Z501,(R (R Z5651 u60 60) u63 63),Z501,Z501⟩,⟨(R u95 Z1608 95),(R Z6878 u54 54),(R u95 Z1608 95),(R u95 Z1608 95)⟩,(R (R Z2838 u87 87) u120 120),(R Z4908 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5968 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1989,(R Z7293 u16 16),Z1989,Z1989⟩,Z3412,(R Z5081 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5116 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z6054,Z932,Z932⟩,⟨Z2053,Z7399,Z2053,Z2053⟩,Z3500⟩,⟨⟨Z186,Z5286,Z186,Z186⟩,⟨(R u30 Z1109 30),Z6300,(R u30 Z1109 30),(R u30 Z1109 30)⟩,(R u107 Z2271 107),(R (R Z4150 u32 32) u78 78)⟩,⟨⟨Z360,(R (R Z5502 u48 48) u63 63),Z360,Z360⟩,⟨Z1341,(R Z6666 u58 58),Z1341,Z1341⟩,(R u113 Z2553 113),(R (R Z4767 u63 63) u78 78)⟩,⟨⟨Z579,(R Z5742 u63 63),Z579,Z579⟩,⟨Z1778,Z6940,Z1778,Z1778⟩,(R Z2993 u126 126),(R Z4951 u63 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5145 u60 60) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,Z6116,Z990,Z990⟩,⟨Z2093,(R Z7447 u92 92),Z2093,Z2093⟩,Z3585⟩,⟨⟨(R u65 Z232 65),(R Z5331 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1147 u94 94),Z6380,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u109 Z2317 109),(R (R Z4404 u48 48) u87 87)⟩,⟨⟨Z387,(R Z5553 u87 87),Z387,Z387⟩,⟨(R Z1410 u92 92),Z6736,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R Z2626 u116 116),(R (R Z4825 u63 63) u87 87)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5780 u32 32) u48 48) u60 60),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1863,(R Z6980 u58 58),Z1863,Z1863⟩,(R (R Z3102 u92 92) u116 116),(R (R Z5016 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5177 u63 63) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,Z6182,Z1008,Z1008⟩,⟨Z2201,(R (R Z7526 u92 92) u116 116),Z2201,Z2201⟩,Z3683⟩,⟨⟨Z286,(R Z5375 u32 32),Z286,Z286⟩,⟨(R u56 Z1208 56),Z6438,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u109 (R u107 Z2419 107) 109),(R Z4556 u32 32)⟩,⟨⟨Z455,Z5601,Z455,Z455⟩,⟨(R u30 Z1527 30),Z6815,(R u30 Z1527 30),(R u30 Z1527 30)⟩,(R Z2783 u120 120),Z4868⟩,⟨⟨Z813,(R Z5827 u63 63),Z813,Z813⟩,⟨Z1950,(R Z7114 u54 54),Z1950,Z1950⟩,Z3324,(R Z5062 u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z5232 u60 60) u87 87),Z159,Z159⟩,⟨Z1067,(R Z6246 u16 16),Z1067,Z1067⟩,⟨(R u107 Z2232 107),(R Z7633 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3830⟩,⟨⟨Z321,(R Z5442 u63 63),Z321,Z321⟩,⟨Z1276,(R Z6488 u58 58),Z1276,Z1276⟩,(R u113 Z2509 113),(R Z4733 u78 78)⟩,⟨⟨(R Z508 u78 78),(R Z5662 u63 63),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u95 (R Z1620 u87 87) 95),Z6889,(R u95 (R Z1620 u87 87) 95),(R u95 (R Z1620 u87 87) 95)⟩,(R u56 Z2847 56),(R Z4913 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5990 u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1993,(R (R Z7302 u16 16) u116 116),Z1993,Z1993⟩,Z3433,(R (R Z5088 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5124 u60 60) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R Z6064 u92 92),Z941,Z941⟩,⟨(R u56 Z2061 56),(R Z7407 u54 54),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3517⟩,⟨⟨Z190,(R Z5300 u60 60),Z190,Z190⟩,⟨Z1125,Z6328,Z1125,Z1125⟩,(R u107 Z2275 107),(R (R Z4172 u48 48) u78 78)⟩,⟨⟨Z369,(R (R Z5520 u63 63) u87 87),Z369,Z369⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z6682 u58 58) u116 116),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u113 Z2557 113),(R Z4785 u87 87)⟩,⟨⟨Z602,(R (R Z5758 u32 32) u60 60),Z602,Z602⟩,⟨Z1782,(R Z6949 u92 92),Z1782,Z1782⟩,Z2999,(R Z4970 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5154 u32 32) u60 60) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z994,Z6124,Z994,Z994⟩,⟨(R Z2100 u120 120),(R Z7475 u54 54),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3602⟩,⟨⟨Z247,(R Z5349 u60 60),Z247,Z247⟩,⟨Z1154,(R Z6388 u54 54),Z1154,Z1154⟩,(R u109 Z2322 109),Z4426⟩,⟨⟨Z393,(R Z5560 u87 87),Z393,Z393⟩,⟨(R Z1434 u32 32),(R Z6765 u16 16),(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R u113 Z2708 113),(R Z4837 u63 63)⟩,⟨⟨Z724,Z5790,Z724,Z724⟩,⟨(R Z1886 u116 116),(R (R Z7027 u54 54) u116 116),(R Z1886 u116 116),(R Z1886 u116 116)⟩,(R u109 Z3145 109),(R Z5028 u63 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5184 u48 48) u60 60) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,(R Z6194 u92 92),Z1018,Z1018⟩,⟨Z2205,Z7554,Z2205,Z2205⟩,Z3708⟩,⟨⟨(R Z295 u78 78),(R Z5387 u60 60),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1222 u32 32),Z6452,(R Z1222 u32 32),(R Z1222 u32 32)⟩,Z2476,(R (R Z4570 u32 32) u48 48)⟩,⟨⟨Z475,(R Z5609 u32 32),Z475,Z475⟩,⟨(R u62 (R u30 Z1538 30) 62),(R (R Z6844 u54 54) u92 92),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,Z2787,(R Z4886 u60 60)⟩,⟨⟨Z823,(R (R Z5846 u48 48) u63 63),Z823,Z823⟩,⟨(R (R Z1969 u46 46) u54 54),(R Z7175 u16 16),(R (R Z1969 u46 46) u54 54),(R (R Z1969 u46 46) u54 54)⟩,Z3372,(R (R Z5072 u63 63) u78 78)⟩⟩,⟨⟨⟨Z164,(R Z5246 u63 63),Z164,Z164⟩,⟨(R Z1090 u87 87),(R Z6266 u16 16),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z2236 107),(R (R Z7678 u54 54) u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3868⟩,⟨⟨Z341,(R Z5459 u48 48),Z341,Z341⟩,⟨Z1301,(R Z6518 u54 54),Z1301,Z1301⟩,(R u113 Z2513 113),(R Z4750 u63 63)⟩,⟨⟨(R u43 Z519 43),(R Z5697 u63 63),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u95 Z1659 95),Z6903,(R u95 Z1659 95),(R u95 Z1659 95)⟩,(R u56 Z2859 56),(R (R Z4920 u63 63) u78 78)⟩,⟨⟨Z905,(R Z6014 u54 54),Z905,Z905⟩,⟨Z2017,(R (R Z7316 u16 16) u54 54),Z2017,Z2017⟩,Z3454,(R (R Z5099 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5130 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,(R Z6088 u54 54),Z960,Z960⟩,⟨Z2076,(R Z7418 u116 116),Z2076,Z2076⟩,Z3546⟩,⟨⟨(R u1 Z195 1),(R (R Z5311 u60 60) u63 63),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,(R Z6336 u54 54),Z1133,Z1133⟩,(R u45 Z2306 45),Z4212⟩,⟨⟨(R Z379 u16 16),(R Z5536 u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1360,(R (R Z6694 u54 54) u58 58),Z1360,Z1360⟩,(R u49 Z2579 49),(R Z4796 u60 60)⟩,⟨⟨(R Z616 u92 92),(R (R Z5765 u32 32) u60 60),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u107 Z1828 107),(R Z6961 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u107 Z3035 107),(R Z4988 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5162 u60 60) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,(R Z6150 u116 116),Z998,Z998⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7484 u54 54) u58 58),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3635⟩,⟨⟨Z267,(R Z5360 u60 60),Z267,Z267⟩,⟨Z1161,Z6406,Z1161,Z1161⟩,(R u109 Z2326 109),(R Z4458 u60 60)⟩,⟨⟨Z397,(R (R Z5572 u48 48) u87 87),Z397,Z397⟩,⟨Z1466,(R (R Z6775 u16 16) u54 54),Z1466,Z1466⟩,(R u113 Z2720 113),Z4853⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z5804 u60 60),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1890,(R (R Z7064 u16 16) u54 54),Z1890,Z1890⟩,(R Z3153 u126 126),(R Z5044 u60 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5197,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1037 u92 92) u116 116),Z6222,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨(R u43 Z2219 43),(R Z7573 u116 116),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3719⟩,⟨⟨(R Z299 u78 78),(R Z5396 u63 63),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1244,Z6468,Z1244,Z1244⟩,(R Z2484 u128 128),(R (R Z4588 u32 32) u63 63)⟩,⟨⟨Z488,(R Z5629 u60 60),Z488,Z488⟩,⟨(R u95 Z1601 95),Z6871,(R u95 Z1601 95),(R u95 Z1601 95)⟩,(R Z2834 u120 120),(R Z4904 u78 78)⟩,⟨⟨(R Z827 u78 78),(R (R (R Z5867 u48 48) u60 60) u63 63),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1981,(R Z7200 u58 58),Z1981,Z1981⟩,Z3392,(R Z5077 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z5263 u48 48),Z175,Z175⟩,⟨Z1095,(R (R Z6278 u16 16) u54 54),Z1095,Z1095⟩,⟨(R u107 Z2240 107),(R (R Z7695 u58 58) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3998⟩,⟨⟨(R Z350 u87 87),(R (R Z5472 u32 32) u63 63),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1307,(R (R Z6554 u54 54) u92 92),Z1307,Z1307⟩,(R u113 Z2517 113),(R Z4756 u78 78)⟩,⟨⟨(R u107 Z545 107),(R Z5710 u32 32),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6917 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2928 113),(R Z4936 u63 63)⟩,⟨⟨Z921,Z6034,Z921,Z921⟩,⟨Z2032,(R (R Z7339 u16 16) u54 54),Z2032,Z2032⟩,Z3463,(R (R Z5104 u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5112 u60 60) u78 78) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,Z6048,Z927,Z927⟩,⟨Z2049,(R (R Z7384 u16 16) u54 54),Z2049,Z2049⟩,Z3493⟩,⟨⟨Z183,(R (R Z5274 u32 32) u60 60),Z183,Z183⟩,⟨(R u30 Z1103 30),Z6294,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u43 Z2251 43),(R (R Z7843 u54 54) u116 116),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z4120 u63 63)⟩,⟨⟨Z356,(R Z5491 u60 60),Z356,Z356⟩,⟨(R u30 Z1319 30),(R Z6634 u116 116),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u49 Z2525 49),(R Z4762 u78 78)⟩,⟨⟨(R u107 Z558 107),Z5726,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1768,Z6933,Z1768,Z1768⟩,Z2987,Z4944⟩⟩,⟨⟨⟨Z35,(R Z5139 u78 78),Z35,Z35⟩,⟨Z986,Z6110,Z986,Z986⟩,⟨Z2086,(R Z7429 u116 116),Z2086,Z2086⟩,Z3575⟩,⟨⟨(R u65 Z226 65),(R Z5328 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u94 94),Z6354,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u109 Z2314 109),(R Z4398 u87 87)⟩,⟨⟨Z384,(R (R (R Z5546 u32 32) u48 48) u87 87),Z384,Z384⟩,⟨(R u95 Z1399 95),Z6719,(R u95 Z1399 95),(R u95 Z1399 95)⟩,(R u113 Z2614 113),(R (R Z4816 u32 32) u87 87)⟩,⟨⟨(R u109 Z657 109),(R (R Z5774 u32 32) u48 48),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1856,(R Z6969 u58 58),Z1856,Z1856⟩,(R (R Z3099 u116 116) u128 128),(R Z5009 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5171 u63 63) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,(R Z6170 u16 16),Z1004,Z1004⟩,⟨(R Z2177 u46 46),(R Z7508 u54 54),(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3672⟩,⟨⟨Z277,(R Z5368 u48 48),Z277,Z277⟩,⟨Z1201,(R Z6430 u116 116),Z1201,Z1201⟩,(R u45 (R u43 Z2393 43) 45),(R Z4536 u48 48)⟩,⟨⟨(R u65 Z434 65),(R Z5598 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u95 Z1507 95),(R Z6802 u54 54),(R u95 Z1507 95),(R u95 Z1507 95)⟩,Z2779,(R Z4862 u32 32)⟩,⟨⟨Z810,(R Z5818 u48 48),Z810,Z810⟩,⟨(R u109 Z1931 109),Z7095,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z3318,(R (R Z5059 u78 78) u87 87)⟩⟩,⟨⟨⟨Z139,(R Z5219 u60 60),Z139,Z139⟩,⟨Z1042,(R Z6240 u16 16),Z1042,Z1042⟩,⟨(R u107 Z2228 107),(R (R Z7623 u54 54) u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3799⟩,⟨⟨Z309,(R Z5420 u87 87),Z309,Z309⟩,⟨Z1254,Z6482,Z1254,Z1254⟩,(R u113 Z2506 113),(R Z4692 u63 63)⟩,⟨⟨Z505,(R Z5653 u32 32),Z505,Z505⟩,⟨(R u95 Z1611 95),(R (R Z6879 u54 54) u58 58),(R u95 Z1611 95),(R u95 Z1611 95)⟩,(R Z2839 u87 87),(R Z4909 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5978,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1990,(R Z7294 u16 16),Z1990,Z1990⟩,Z3413,(R (R Z5083 u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5117 u32 32) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,Z6056,Z933,Z933⟩,⟨(R u56 Z2055 56),(R Z7401 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3501⟩,⟨⟨Z187,(R Z5295 u60 60),Z187,Z187⟩,⟨(R u30 Z1112 30),Z6304,(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R u107 Z2272 107),(R (R Z4152 u32 32) u78 78)⟩,⟨⟨Z363,(R (R Z5507 u60 60) u63 63),Z363,Z363⟩,⟨Z1342,(R (R Z6674 u54 54) u116 116),Z1342,Z1342⟩,(R u113 Z2554 113),(R Z4774 u32 32)⟩,⟨⟨(R Z587 u16 16),(R (R Z5744 u48 48) u60 60),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1779,(R Z6941 u116 116),Z1779,Z1779⟩,(R Z2994 u126 126),Z4955⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5147 u63 63) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z991,Z6118,Z991,Z991⟩,⟨(R Z2096 u120 120),(R (R Z7448 u92 92) u116 116),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3586⟩,⟨⟨(R u65 Z237 65),(R Z5333 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1149,(R Z6382 u116 116),Z1149,Z1149⟩,(R u109 Z2319 109),(R (R Z4418 u63 63) u87 87)⟩,⟨⟨Z390,(R (R Z5554 u48 48) u87 87),Z390,Z390⟩,⟨Z1415,Z6742,Z1415,Z1415⟩,(R u56 Z2647 56),Z4827⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5782 u32 32) u48 48) u63 63),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1876,(R (R Z6996 u92 92) u116 116),Z1876,Z1876⟩,(R (R (R Z3103 u92 92) u116 116) u128 128),(R (R Z5018 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5178 u48 48) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z6186,Z1009,Z1009⟩,⟨Z2202,(R (R Z7527 u54 54) u92 92),Z2202,Z2202⟩,Z3684⟩,⟨⟨Z289,(R (R Z5377 u32 32) u48 48),Z289,Z289⟩,⟨(R u56 Z1211 56),Z6440,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u109 (R u107 Z2420 107) 109),(R Z4560 u32 32)⟩,⟨⟨Z459,(R Z5603 u48 48),Z459,Z459⟩,⟨(R u62 (R u30 Z1528 30) 62),Z6823,(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,(R (R Z2784 u120 120) u126 126),Z4869⟩,⟨⟨Z820,(R (R Z5831 u48 48) u63 63),Z820,Z820⟩,⟨Z1956,Z7155,Z1956,Z1956⟩,Z3326,(R Z5067 u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z5234 u63 63) u87 87),Z160,Z160⟩,⟨Z1076,(R Z6248 u16 16),Z1076,Z1076⟩,⟨(R u107 Z2233 107),(R Z7646 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3854⟩,⟨⟨Z323,Z5443,Z323,Z323⟩,⟨Z1278,(R Z6494 u92 92),Z1278,Z1278⟩,(R u113 Z2510 113),Z4735⟩,⟨⟨(R Z510 u78 78),(R (R Z5667 u32 32) u48 48),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u95 (R Z1622 u87 87) 95),Z6895,(R u95 (R Z1622 u87 87) 95),(R u95 (R Z1622 u87 87) 95)⟩,(R u64 (R u56 Z2849 56) 64),(R Z4915 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5992 u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1994,(R (R Z7303 u16 16) u54 54),Z1994,Z1994⟩,Z3434,(R Z5090 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5126 u63 63) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z957,(R Z6082 u116 116),Z957,Z957⟩,⟨Z2062,Z7411,Z2062,Z2062⟩,Z3519⟩,⟨⟨Z192,(R Z5302 u63 63),Z192,Z192⟩,⟨Z1127,(R Z6330 u116 116),Z1127,Z1127⟩,(R u107 Z2276 107),(R (R Z4180 u60 60) u78 78)⟩,⟨⟨Z372,(R Z5521 u87 87),Z372,Z372⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z6684 u58 58) u116 116),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u113 Z2558 113),Z4788⟩,⟨⟨(R Z612 u92 92),(R (R Z5760 u32 32) u63 63),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u43 Z1789 43),(R Z6954 u116 116),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u107 Z3028 107),(R (R Z4978 u63 63) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5156 u32 32) u63 63) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z995,Z6126,Z995,Z995⟩,⟨(R Z2101 u120 120),Z7476,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3603⟩,⟨⟨Z261,(R Z5351 u63 63),Z261,Z261⟩,⟨Z1155,Z6392,Z1155,Z1155⟩,(R u109 Z2323 109),(R Z4430 u32 32)⟩,⟨⟨Z394,(R (R Z5565 u63 63) u87 87),Z394,Z394⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z6766 u16 16),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,(R u113 Z2712 113),(R Z4846 u60 60)⟩,⟨⟨(R Z746 u16 16),(R Z5791 u48 48),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1887 u116 116),(R Z7031 u54 54),(R Z1887 u116 116),(R Z1887 u116 116)⟩,(R u109 Z3147 109),Z5030⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5186 u48 48) u63 63) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1021,(R Z6196 u92 92),Z1021,Z1021⟩,⟨(R u43 Z2213 43),(R (R Z7557 u54 54) u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3710⟩,⟨⟨Z296,(R Z5389 u63 63),Z296,Z296⟩,⟨Z1238,(R Z6454 u92 92),Z1238,Z1238⟩,Z2479,(R (R Z4572 u32 32) u48 48)⟩,⟨⟨Z478,(R (R Z5612 u32 32) u48 48),Z478,Z478⟩,⟨(R u62 (R u30 Z1539 30) 62),Z6866,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,(R u56 Z2797 56),(R Z4893 u63 63)⟩,⟨⟨(R Z824 u78 78),(R (R Z5854 u48 48) u60 60),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1970,(R (R Z7184 u16 16) u54 54),Z1970,Z1970⟩,Z3375,(R Z5073 u78 78)⟩⟩,⟨⟨⟨Z165,(R Z5257 u63 63),Z165,Z165⟩,⟨(R Z1091 u87 87),(R Z6272 u16 16),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z2237 107),(R Z7682 u54 54),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3875⟩,⟨⟨(R Z347 u87 87),(R Z5461 u60 60),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1304,(R Z6542 u92 92),Z1304,Z1304⟩,(R u113 Z2514 113),(R Z4752 u78 78)⟩,⟨⟨(R u43 Z522 43),(R (R Z5701 u48 48) u63 63),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z6910,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,(R u56 (R Z2863 u54 54) 56),Z4921⟩,⟨⟨Z906,(R Z6016 u54 54),Z906,Z906⟩,⟨Z2018,(R (R Z7322 u16 16) u92 92),Z2018,Z2018⟩,Z3458,(R (R Z5101 u63 63) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5133 u48 48) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z6092,Z970,Z970⟩,⟨Z2077,(R Z7419 u54 54),Z2077,Z2077⟩,Z3547⟩,⟨⟨(R u1 Z200 1),Z5316,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1134,Z6338,Z1134,Z1134⟩,(R u45 Z2308 45),(R Z4216 u32 32)⟩,⟨⟨Z380,(R (R Z5537 u48 48) u87 87),Z380,Z380⟩,⟨Z1362,(R (R Z6696 u54 54) u58 58),Z1362,Z1362⟩,(R u49 Z2588 49),(R Z4798 u63 63)⟩,⟨⟨(R Z617 u92 92),(R (R Z5767 u32 32) u63 63),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1833,Z6965,Z1833,Z1833⟩,(R u107 Z3037 107),Z4991⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5164 u63 63) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R Z6152 u116 116),Z999,Z999⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7497 u54 54),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3652⟩,⟨⟨Z268,(R Z5362 u63 63),Z268,Z268⟩,⟨Z1164,(R Z6410 u92 92),Z1164,Z1164⟩,(R u109 Z2328 109),(R Z4476 u32 32)⟩,⟨⟨Z398,(R (R Z5574 u60 60) u87 87),Z398,Z398⟩,⟨(R u30 Z1471 30),Z6780,(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u113 Z2725 113),(R Z4854 u48 48)⟩,⟨⟨(R u95 Z758 95),(R Z5806 u63 63),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u45 Z1892 45),Z7069,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u95 Z3250 95),(R Z5046 u63 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5199,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1038 u116 116),(R Z6226 u58 58),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u43 Z2223 43),(R Z7574 u54 54),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3733⟩,⟨⟨Z300,(R Z5398 u48 48),Z300,Z300⟩,⟨(R (R Z1249 u87 87) u120 120),Z6472,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,(R Z2485 u128 128),(R Z4620 u63 63)⟩,⟨⟨Z489,(R Z5631 u63 63),Z489,Z489⟩,⟨(R u95 Z1602 95),(R Z6872 u58 58),(R u95 Z1602 95),(R u95 Z1602 95)⟩,(R (R Z2835 u87 87) u120 120),(R Z4905 u78 78)⟩,⟨⟨(R Z829 u78 78),Z5956,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1982,Z7227,Z1982,Z1982⟩,Z3394,(R (R Z5078 u32 32) u78 78)⟩⟩,⟨⟨⟨Z176,(R Z5265 u60 60),Z176,Z176⟩,⟨(R u30 Z1097 30),(R (R Z6279 u16 16) u54 54),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u107 Z2241 107),(R (R Z7754 u92 92) u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z4012 u32 32)⟩,⟨⟨(R Z351 u87 87),(R Z5478 u60 60),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1308 30),(R (R Z6556 u54 54) u92 92),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u113 Z2518 113),(R Z4757 u78 78)⟩,⟨⟨(R u107 Z547 107),(R Z5711 u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6919 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2934 113),(R Z4938 u87 87)⟩,⟨⟨Z922,(R Z6038 u16 16),Z922,Z922⟩,⟨Z2043,(R (R (R Z7357 u16 16) u92 92) u116 116),Z2043,Z2043⟩,Z3464,(R (R (R Z5105 u32 32) u78 78) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18733 ok18733)
