import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s10461 : Store4 := (node (node (node (node (node (lf 9518817189505810874372) (lf 1630359) (lf 13825065018) (lf 9518817189505810874372)) (node (lf 30239724216359) (lf 140203907735727) (lf 9002677715489687502856) (lf 30239724216359)) (node (lf 4094107669) (lf 3162411) (lf 114354578391076) (lf 4094107669)) (node (lf 1613893) (lf 116557896908816) (lf 1098981670956531762) (lf 1613893))) (node (node (lf 13959831694) (lf 1007691) (lf 116561923440716) (lf 13959831694)) (node (lf 57727649128457) (lf 17114783927) (lf 3221520396) (lf 57727649128457)) (node (lf 104465954168982) (lf 3408193) (lf 1153022668266995748) (lf 104465954168982)) (node (lf 13893214411) (lf 131951596797976) (lf 13893214411) (lf 13893214411))) (node (node (lf 119309428007049) (lf 14832804045) (lf 6715389541134645952528) (lf 119309428007049)) (node (lf 33538393350157) (lf 114852565098911132447113276) (lf 1062930883167944724) (lf 33538393350157)) (node (lf 101717040758936) (lf 3375457) (lf 1044936275599491110) (lf 101717040758936)) (node (lf 62127843434573) (lf 11275075624) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 1302559) (lf 13282160193960349040680) (lf 918828887084318764) (lf 1302559)) (node (lf 62126769446953) (lf 70927023611969) (lf 9445831925420820168724) (lf 62126769446953)) (node (lf 35738356211759) (lf 3506557) (lf 127550328553520) (lf 35738356211759)) (node (lf 679955) (lf 11677728814) (lf 679955) (lf 679955)))) (node (node (node (lf 1122313) (lf 5973385289) (lf 1015866) (lf 1122313)) (node (lf 57727112241189) (lf 141303419347177) (lf 1044909887320260616) (lf 57727112241189)) (node (lf 7852204053) (lf 3424565) (lf 101158828261412) (lf 7852204053)) (node (lf 14228717765) (lf 139647641436176) (lf 1153055653616320562) (lf 14228717765))) (node (node (lf 5704458261) (lf 1810635) (lf 116562057658446) (lf 5704458261)) (node (lf 1417261) (lf 17248886969) (lf 103358119886860) (lf 1417261)) (node (lf 135252682399894) (lf 3547567) (lf 1099008059235991588) (lf 135252682399894)) (node (lf 1062963875027697860) (lf 94568603549726) (lf 1062963875027697860) (lf 1062963875027697860))) (node (node (lf 972878684850667656) (lf 778319) (lf 6346391613663047041048) (lf 972878684850667656)) (node (lf 1933485) (lf 115457138711704186634616894) (lf 1062930883167993876) (lf 1933485)) (node (lf 1548349) (lf 3514795) (lf 101158828245034) (lf 1548349)) (node (lf 62128917192781) (lf 11543199788) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 999903581552459918) (lf 7315742763) (lf 7600977387255553949740) (lf 999903581552459918)) (node (lf 32439284424723) (lf 70926084087873) (lf 114354578309156) (lf 32439284424723)) (node (lf 34638576148511) (lf 3408255) (lf 936849882931986480) (lf 34638576148511)) (node (lf 102762974726248130400632852) (lf 12214337590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)))) (node (node (node (lf 109962438246537) (lf 14564368585) (lf 13825065024) (lf 109962438246537)) (node (lf 57728185999399) (lf 8389566579) (lf 74770146443272) (lf 57728185999399)) (node (lf 7852040213) (lf 3424567) (lf 129749620244516) (lf 7852040213)) (node (lf 13893181639) (lf 100065759117336) (lf 13893181639) (lf 13893181639))) (node (node (lf 3691241495) (lf 2056347) (lf 139652204838996) (lf 3691241495)) (node (lf 59926672416811) (lf 8523849851) (lf 140746078683148) (lf 59926672416811)) (node (lf 3825655833) (lf 3457359) (lf 114354578391078) (lf 3825655833)) (node (lf 100949364644900102929465358) (lf 116558836432926) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 1302683) (lf 1826975) (lf 7527046284777389129752) (lf 1302683)) (node (lf 61026049810471) (lf 140204578824383) (lf 846758097833050132) (lf 61026049810471)) (node (lf 68723570860077) (lf 3482023) (lf 101158828261418) (lf 68723570860077)) (node (lf 114912858316945) (lf 11543511084) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 4362330129) (lf 68727060930637) (lf 14965588004) (lf 4362330129)) (node (lf 7852204083) (lf 3350935) (lf 3355787300) (lf 7852204083)) (node (lf 105015642808479) (lf 3539327) (lf 1044949469739221040) (lf 105015642808479)) (node (lf 9002984002601856041108) (lf 116560447045686) (lf 9002984002601856041108) (lf 9002984002601856041108)))) (node (node (node (lf 96217938927759) (lf 14564270233) (lf 1015872) (lf 96217938927759)) (node (lf 57727649128485) (lf 8523800631) (lf 1152996279987863560) (lf 57727649128485)) (node (lf 1499191) (lf 3506491) (lf 936849882931986468) (lf 1499191)) (node (lf 99135754527527676485861384) (lf 112160387203096) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 1253401) (lf 8389402717) (lf 16107143280) (lf 1253401)) (node (lf 33538124898317) (lf 114852675792889672658419804) (lf 81367081975828) (lf 33538124898317)) (node (lf 101717107875993) (lf 3424597) (lf 103358119952422) (lf 101717107875993)) (node (lf 8191291231262545068174) (lf 139648580960286) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 14765211796) (lf 7315693605) (lf 774706001218994206) (lf 14765211796)) (node (lf 130854635823246) (lf 2105473) (lf 9002839851673342902292) (lf 130854635823246)) (node (lf 35738356244535) (lf 3375485) (lf 1153022668266995754) (lf 35738356244535)) (node (lf 114912724066449) (lf 11677417518) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 6510092313) (lf 1957999) (lf 14160379942) (lf 6510092313)) (node (lf 3422855189) (lf 3424537) (lf 140746078634020) (lf 3422855189)) (node (lf 139650796011694) (lf 95667175669776) (lf 1071957873766367282) (lf 139650796011694)) (node (lf 974919) (lf 139650191573046) (lf 974919) (lf 974919))))) (node (node (node (node (lf 2483101701) (lf 2023575) (lf 14227767354) (lf 2483101701)) (node (lf 26940786663461) (lf 139654084813006) (lf 74769341120520) (lf 26940786663461)) (node (lf 7852236857) (lf 3309867) (lf 127550328537124) (lf 7852236857)) (node (lf 46734412161093) (lf 9664462864) (lf 1153024867290284082) (lf 46734412161093))) (node (node (lf 13959831688) (lf 614427) (lf 13690994764) (lf 13959831688)) (node (lf 15570763945) (lf 16577896633) (lf 103358119837708) (lf 15570763945)) (node (lf 135252682408119) (lf 3440961) (lf 1098981670956531748) (lf 135252682408119)) (node (lf 13826097355) (lf 10201563160) (lf 13826097355) (lf 13826097355))) (node (node (lf 828746454143238280) (lf 1810645) (lf 774698304637599760) (lf 828746454143238280)) (node (lf 33538124849165) (lf 114852675792886373586534460) (lf 1098959680723779604) (lf 33538124849165)) (node (lf 94902964506261946789871642) (lf 3408225) (lf 1153022668266995750) (lf 94902964506261946789871642)) (node (lf 53331750412361) (lf 131952670539816) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 86441664369572064459407374) (lf 16175145161) (lf 7527172396562072010796) (lf 86441664369572064459407374)) (node (lf 62125695639569) (lf 70926889525345) (lf 3221536804) (lf 62125695639569)) (node (lf 69823350956087) (lf 3539325) (lf 129749620244528) (lf 69823350956087)) (node (lf 1745107) (lf 131953073193006) (lf 1745107) (lf 1745107)))) (node (node (node (lf 40134926016521) (lf 5973385241) (lf 17046683706) (lf 40134926016521)) (node (lf 31339370061863) (lf 132507057856721) (lf 1098953083654012936) (lf 31339370061863)) (node (lf 4093943829) (lf 3506485) (lf 103358119952420) (lf 4093943829)) (node (lf 14228750533) (lf 86871619387416) (lf 9445831945212029468728) (lf 14228750533))) (node (node (lf 14295441557) (lf 2056413) (lf 13825441870) (lf 14295441557)) (node (lf 26941055131685) (lf 1153056760913527000) (lf 140746078633996) (lf 26941055131685)) (node (lf 1515577) (lf 3408201) (lf 1153055653616320548) (lf 1515577)) (node (lf 1062970472298815690) (lf 100066161770526) (lf 1062970472298815690) (lf 1062970472298815690))) (node (node (lf 972878684850651272) (lf 1040479) (lf 6420241640352802766872) (lf 972878684850651272)) (node (lf 26941189349415) (lf 115457138711704186097745982) (lf 1062930883168043028) (lf 26941189349415)) (node (lf 4362575931) (lf 3309923) (lf 103358119936042) (lf 4362575931)) (node (lf 62128917192777) (lf 11543248940) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 8191210140077751713934) (lf 7449960491) (lf 918828888426643500) (lf 8191210140077751713934)) (node (lf 4094107699) (lf 17249067249) (lf 127550328455204) (lf 4094107699)) (node (lf 69823216705591) (lf 3441023) (lf 1044936275599491120) (lf 69823216705591)) (node (lf 9003002018649834406084) (lf 109963377180726) (lf 9003002018649834406084) (lf 9003002018649834406084)))) (node (node (node (lf 2885787659) (lf 1777877) (lf 14227767360) (lf 2885787659)) (node (lf 57727112241161) (lf 8389566565) (lf 1044909887320277000) (lf 57727112241161)) (node (lf 11363464596172407341076) (lf 3359035) (lf 134148203626532) (lf 11363464596172407341076)) (node (lf 13826064583) (lf 10201022488) (lf 13826064583) (lf 13826064583))) (node (node (lf 10671562903) (lf 9224371956932425629850) (lf 16107044960) (lf 10671562903)) (node (lf 33538124898341) (lf 8389615675) (lf 101158828261388) (lf 33538124898341)) (node (lf 35737953558569) (lf 3490127) (lf 127550328537126) (lf 35737953558569)) (node (lf 100949364644900102929432590) (lf 10603986974) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 12684845205) (lf 106390194929471084095537232) (lf 7600833261072361553944) (lf 12684845205)) (node (lf 12752117902) (lf 9445881521099734106334) (lf 1098959680723894292) (lf 12752117902)) (node (lf 8389140541) (lf 3506545) (lf 129749620244522) (lf 8389140541)) (node (lf 114912858284177) (lf 11543740460) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 6509813777) (lf 68727060930605) (lf 14965669924) (lf 6509813777)) (node (lf 4094058533) (lf 3514795) (lf 101158828195876) (lf 4094058533)) (node (lf 140200551833759) (lf 548928) (lf 1099008059235991600) (lf 140200551833759)) (node (lf 729159) (lf 12214599734) (lf 729159) (lf 729159)))) (node (node (node (lf 113810124972175) (lf 1777817) (lf 17046683712) (lf 113810124972175)) (node (lf 57728185999397) (lf 7986798647) (lf 1044909887320375304) (lf 57728185999397)) (node (lf 93694038668630720082395158) (lf 3522875) (lf 1044936275599491108) (lf 93694038668630720082395158)) (node (lf 114912455614601) (lf 113259898847256) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 84628054252196339615170568) (lf 6241820749) (lf 17046683772) (lf 84628054252196339615170568)) (node (lf 33538393350181) (lf 114852675792889672658419772) (lf 81367216193556) (lf 33538393350181)) (node (lf 12416639145) (lf 3490133) (lf 127550328553510) (lf 12416639145)) (node (lf 1712209) (lf 95668786282536) (lf 1712209) (lf 1712209))) (node (node (lf 120958896783508) (lf 7047274535) (lf 7527046288075924013086) (lf 120958896783508)) (node (lf 35737416622121) (lf 70927023841377) (lf 9445561709443177447444) (lf 35737416622121)) (node (lf 35738356244527) (lf 3391869) (lf 1099008059235991594) (lf 35738356244527)) (node (lf 132505178579089) (lf 11677466670) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 6510092305) (lf 69826572574767) (lf 127558314950694) (lf 6510092305)) (node (lf 7852154917) (lf 3490079) (lf 3355836452) (lf 7852154917)) (node (lf 139650796011678) (lf 100065222246416) (lf 1098979471933243442) (lf 139650796011678)) (node (lf 581655) (lf 524346) (lf 581655) (lf 581655))))) (node (node (node (node (lf 2483134469) (lf 9076798002143725928598) (lf 786490) (lf 2483134469)) (node (lf 31338833174565) (lf 1974385) (lf 74770012209160) (lf 31338833174565)) (node (lf 3825508373) (lf 3375413) (lf 134148203610148) (lf 3825508373)) (node (lf 117111747322053) (lf 131951059927056) (lf 1153025966801928242) (lf 117111747322053))) (node (node (lf 82814444134824463330082835) (lf 1007643) (lf 13691224140) (lf 82814444134824463330082835)) (node (lf 32438747488267) (lf 17248985273) (lf 140746078584844) (lf 32438747488267)) (node (lf 1107989974287310998) (lf 3506497) (lf 1153024867290284068) (lf 1107989974287310998)) (node (lf 1679437) (lf 139648178307096) (lf 1679437) (lf 1679437))) (node (node (lf 972861642219094152) (lf 1810637) (lf 9371720687753653223440) (lf 972861642219094152)) (node (lf 59926403915789) (lf 2089087) (lf 1153002877057531924) (lf 59926403915789)) (node (lf 94905178124558541550665770) (lf 3440993) (lf 1044949469739221030) (lf 94905178124558541550665770)) (node (lf 62128917192783) (lf 11275305000) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 999886538786652302) (lf 16175145129) (lf 7600959372857044434988) (lf 999886538786652302)) (node (lf 62126769446929) (lf 70926889525313) (lf 3355754532) (lf 62126769446929)) (node (lf 69823350956079) (lf 3359103) (lf 134148203626544) (lf 69823350956079)) (node (lf 102762974726248130400632900) (lf 11677958190) (lf 102762974726248130400632900) (lf 102762974726248130400632900)))) (node (node (node (lf 92919001391241) (lf 6510288969) (lf 13422362688) (lf 92919001391241)) (node (lf 26940786663433) (lf 1153054011597586640) (lf 1152996279987765256) (lf 26940786663433)) (node (lf 7852236837) (lf 3522869) (lf 107756703334436) (lf 7852236837)) (node (lf 1630279) (lf 94568200896536) (lf 9445831947411052724284) (lf 1630279))) (node (node (lf 14228324501) (lf 1810587) (lf 14227865684) (lf 14228324501)) (node (lf 33538393350187) (lf 1153056760913395896) (lf 3355836428) (lf 33538393350187)) (node (lf 4362543159) (lf 3424585) (lf 3355836454) (lf 4362543159)) (node (lf 1062970472298815684) (lf 10603675678) (lf 1062970472298815684) (lf 1062970472298815684))) (node (node (lf 3959676955) (lf 778271) (lf 6715389545532692463640) (lf 3959676955)) (node (lf 61026184060971) (lf 115457138711701987074490430) (lf 1098959680723877908) (lf 61026184060971)) (node (lf 68723839311931) (lf 3342691) (lf 134148203610154) (lf 68723839311931)) (node (lf 62128917192721) (lf 109962706092076) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 4362330137) (lf 1941613) (lf 927836087681400876) (lf 4362330137)) (node (lf 3825623077) (lf 17249059056) (lf 140746078601252) (lf 3825623077)) (node (lf 69823216705567) (lf 3473791) (lf 1062950674377408560) (lf 69823216705567)) (node (lf 8117540287063797563540) (lf 112162400469046) (lf 8117540287063797563540) (lf 8117540287063797563540)))) (node (node (node (lf 81000834017446539126980612) (lf 14564368537) (lf 786496) (lf 81000834017446539126980612)) (node (lf 31339370061861) (lf 8389566549) (lf 1152996279987781640) (lf 31339370061861)) (node (lf 11363716799950966112292) (lf 3391803) (lf 140746078699556) (lf 11363716799950966112292)) (node (lf 99135754527527676485877828) (lf 10201071640) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 12282175639) (lf 6510321749) (lf 1015904) (lf 12282175639)) (node (lf 24741897609229) (lf 8523833403) (lf 140746078699532) (lf 24741897609229)) (node (lf 4362543145) (lf 3375445) (lf 140746078683174) (lf 4362543145)) (node (lf 100949364644899552838074382) (lf 131951999451166) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 14832607381) (lf 13060808272824844976194) (lf 6420241643651337650206) (lf 14832607381)) (node (lf 15973466287) (lf 9445881521099733975230) (lf 1153002877057646612) (lf 15973466287)) (node (lf 1548460) (lf 3449251) (lf 140746078699562) (lf 1548460)) (node (lf 132505178595473) (lf 139649520484396) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 6510092319) (lf 132507057627309) (lf 127558314950692) (lf 6510092319)) (node (lf 4094058517) (lf 3293453) (lf 103358119886884) (lf 4094058517)) (node (lf 140200551768223) (lf 786499) (lf 846777889042399282) (lf 140200551768223)) (node (lf 974937) (lf 131953610063926) (lf 974937) (lf 974937)))) (node (node (node (lf 113811198713999) (lf 1007709) (lf 13422788680) (lf 113811198713999)) (node (lf 57727112224777) (lf 2089207) (lf 1098953083654127624) (lf 57727112224777)) (node (lf 93696104730989123407855654) (lf 3350935) (lf 1062950674377408548) (lf 93696104730989123407855654)) (node (lf 8560262142083443769480) (lf 116558433779736) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 101715094462601) (lf 8389369941) (lf 6346364587667236257808) (lf 101715094462601)) (node (lf 26941055082509) (lf 114852675792889672658288700) (lf 828743699055018004) (lf 26941055082509)) (node (lf 12416639129) (lf 3539285) (lf 140746078699558) (lf 12416639129)) (node (lf 44535523156041) (lf 11274813480) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 14765490330) (lf 1908841) (lf 7600833264370896437278) (lf 14765490330)) (node (lf 62126769446959) (lf 70927023841345) (lf 9002857866071852417044) (lf 62126769446959)) (node (lf 35738356244511) (lf 3416479) (lf 101158828261424) (lf 35738356244511)) (node (lf 132505178546321) (lf 113261375242286) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 3020234789) (lf 62129856700463) (lf 127558314950704) (lf 3020234789)) (node (lf 7852154901) (lf 3178789) (lf 101158828245028) (lf 7852154901)) (node (lf 8657575985) (lf 9664151568) (lf 1153022668266995762) (lf 8657575985)) (node (lf 974871) (lf 13422362682) (lf 974871) (lf 974871))))) (node (node (node (node (lf 2617319431) (lf 6510288981) (lf 16107044922) (lf 2617319431)) (node (lf 22542605918217) (lf 111225898279995991998988336) (lf 74770146426888) (lf 22542605918217)) (node (lf 7852204069) (lf 3391797) (lf 140746078683172) (lf 7852204069)) (node (lf 13691846853) (lf 9664692240) (lf 1153049056546455602) (lf 13691846853))) (node (node (lf 1220629) (lf 1810643) (lf 139651667968076) (lf 1220629)) (node (lf 10994736874783114616842) (lf 16443580601) (lf 3221569548) (lf 10994736874783114616842)) (node (lf 135252279746710) (lf 3522881) (lf 1044949469739221028) (lf 135252279746710)) (node (lf 990906280989769924) (lf 92369580261406) (lf 990906280989769924) (lf 990906280989769924))) (node (node (lf 972878684850667668) (lf 794719) (lf 918813493921579024) (lf 972878684850667668)) (node (lf 1540269) (lf 115457138711704186634747998) (lf 81367082024980) (lf 1540269)) (node (lf 94905178124558541550665754) (lf 3490145) (lf 3355836458) (lf 94905178124558541550665754)) (node (lf 53331750395977) (lf 100067101294636) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 999903581552459926) (lf 131957033337000) (lf 900814489917128748) (lf 999903581552459926)) (node (lf 3959873587) (lf 70926889394241) (lf 101158828163108) (lf 3959873587)) (node (lf 34638576148527) (lf 3383707) (lf 140746078699568) (lf 34638576148527)) (node (lf 102762089264516544363790356) (lf 12214288438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)))) (node (node (node (lf 110511187435657) (lf 6510288921) (lf 13690830912) (lf 110511187435657)) (node (lf 57727649128487) (lf 2007157) (lf 74770012225544) (lf 57727649128487)) (node (lf 7852236821) (lf 3359031) (lf 127550328553508) (lf 7852236821)) (node (lf 5302198343) (lf 95667712540696) (lf 9002947964452679057476) (lf 5302198343))) (node (node (lf 3691192343) (lf 1663131) (lf 14228095060) (lf 3691192343)) (node (lf 26941055131661) (lf 1153056760108089528) (lf 103358119936012) (lf 26941055131661)) (node (lf 3825655849) (lf 3359055) (lf 101158828245030) (lf 3825655849)) (node (lf 100949364644900102929465414) (lf 10603724830) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 3959644179) (lf 2089183) (lf 774702702684110872) (lf 3959644179)) (node (lf 25841409253391) (lf 141304358887615) (lf 828743699055132692) (lf 25841409253391)) (node (lf 8389107771) (lf 3342697) (lf 140746078683178) (lf 8389107771)) (node (lf 132505178595533) (lf 116559775957036) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 6509813785) (lf 68727060930667) (lf 139646432968762) (lf 6509813785)) (node (lf 3825623061) (lf 3293443) (lf 3221569572) (lf 3825623061)) (node (lf 69823216672799) (lf 3506559) (lf 1153022668266995760) (lf 69823216672799)) (node (lf 9003002018649834406036) (lf 113261912113206) (lf 9003002018649834406036) (lf 9003002018649834406036)))) (node (node (node (lf 1171471) (lf 1777865) (lf 16107044928) (lf 1171471)) (node (lf 26940786647049) (lf 2007252) (lf 1044909887320358920) (lf 26940786647049)) (node (lf 11363716799950966112276) (lf 3440955) (lf 846777889042399268) (lf 11363716799950966112276)) (node (lf 99135754527527676485877768) (lf 109961363914776) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 12282224791) (lf 6510321741) (lf 17046683744) (lf 12282224791)) (node (lf 59926403964965) (lf 2081019) (lf 81366679322644) (lf 59926403964965)) (node (lf 4362543129) (lf 3391829) (lf 101158828261414) (lf 4362543129)) (node (lf 113813078204559) (lf 10604216350) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 12617728148) (lf 7047258149) (lf 6715389548831227346974) (lf 12617728148)) (node (lf 15973343374) (lf 9445881518900173848766) (lf 6936804515414115024916) (lf 15973343374)) (node (lf 1564735) (lf 3187075) (lf 1062950674377408554) (lf 1564735)) (node (lf 132505178579145) (lf 100067235512366) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 6509764625) (lf 16108069068) (lf 14965669926) (lf 6509764625)) (node (lf 7852236851) (lf 3424531) (lf 134148203560996) (lf 7852236851)) (node (lf 105015575691422) (lf 83572547584016) (lf 855785088431358002) (lf 105015575691422)) (node (lf 729111) (lf 12214829110) (lf 729111) (lf 729111)))) (node (node (node (lf 3288473613) (lf 761883) (lf 139651399532616) (lf 3288473613)) (node (lf 57728186064937) (lf 2023607) (lf 2818867212) (lf 57728186064937)) (node (lf 93696104730989123407855638) (lf 3375425) (lf 1098979471933243428) (lf 93696104730989123407855638)) (node (lf 5302231115) (lf 10201333784) (lf 5302231115) (lf 5302231115))) (node (node (lf 101715094446217) (lf 8389369933) (lf 6346391609265000529936) (lf 101715094446217)) (node (lf 59926672416805) (lf 114852675792889672121417788) (lf 846758097832935444) (lf 59926672416805)) (node (lf 12416524441) (lf 3318163) (lf 936849882931986470) (lf 12416524441)) (node (lf 53331750412365) (lf 116559507521576) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 14765490324) (lf 62129453998121) (lf 86869740568606) (lf 14765490324)) (node (lf 35737416605737) (lf 70927023743041) (lf 9445579723841686962196) (lf 35737416605737)) (node (lf 69823350956091) (lf 3441021) (lf 104457765797936) (lf 69823350956091)) (node (lf 696403) (lf 116559910174766) (lf 696403) (lf 696403))) (node (node (lf 10773348923201055662084) (lf 69826438094895) (lf 666607514057605128) (lf 10773348923201055662084)) (node (lf 4094107685) (lf 3326245) (lf 103358119936036) (lf 4094107685)) (node (lf 96718788228421268288241712) (lf 9664200720) (lf 1044938474622779442) (lf 96718788228421268288241712)) (node (lf 1777815) (lf 13690830906) (lf 1777815) (lf 1777815))))))
set_option maxRecDepth 524288 in
private def p10461 : Prog := (q (q (ReplayFast.packedGroup 6 0x139a13dc4bd01fa147a124c16504f506c60d981b103f20922157c29d05d60aba16ac3e9006b00d414f813d024d09ce17282728587081c1aa4273847e0b0a0efc239040e077a081c2b902060afa127c2b1057d08be175829d055a0aac132814083df084c0f741e584720c020a8c2b304e605420ddc2d5049e0a040bb4181868e0cec12381e5037606020ecc23d03bd0176117805c82a3054415f41a783b206140d3433984820ce20d5c27503550aee13682ba86bb0ac4159846e863b14ac27080f90b110c6e1ae85170aea03e426b42fd86360d3a011c00f00450a1e0df82108507006c16941d38562074a13ec1c703060c741234215842a0a0a060c17f02460aea025c27d0182012c14340c184fa0302050c187014108c617e8231017e02ac2ad42318ae602dc2a6422b845608c402c4473805610b2194c369062a051a0cac32903290ce60158058850700ac2444225806e05c42c841e18506035205dc23f017500960f08024843308d4112414585620512105c20b04310b0e0a680ba80d3014403441df852a0ce40ef40a1848602820f4c10909b203b4261409d813a0b0c0f484eb012e124a238c36f0aae02fc2a4436f815602dc2b640a1842a0282161c09d092e140c0438532844b081c123414585ba058a0a1c145044a050a15dc2bb043a0b0a0fec269014d047608e81fd08e2026423d41fd811e020c23a411d88e611f40448476823704740fe811a80ff000c03f4367800a01fa1aec35d099e042c284435d81ea03cc25e42c784fe0b1a17bc20d0386091a0f6c239048d06be1b6836f06620d1c0d781f3048d028601581ec813b027404c808f0142120a04ec2f7013a022424742f785ee1212185c30b013a0224248430b8a76021c24d42fd89ee14a4058850485ef024c271422d845a0bdc2b180ab0a210bde05880b709f508b62a98547017e13c2084c22d05ee144c08484ba85ef041c08284d2845b15ec26781110a11084611b824683bb08dc0e48246823f0a3c0f5405f84220bf202bc057045a017a08bc2f705fd030e07b811e80470774011405b80a2016a060c19f036101a600c806881770acc13882be8173077c185811681670c2c16640ad815a02e4059854b0186129a05cc0ab017a02ec25440b3816602d425740ad815a13fc25080b909dd02b6056849f018213d2056c0af015a128a1aac23503bd0d4e1a983550b5e160a1aac0f701f614921a9c52b06a616320e9c1d3048d0d4e0798588866f091402e430b86760c2a166c14f066d074e0e9834084f709ec166428d83760a320c0c181034d0d4614a834f856616920c9c19304090c6e0a3831b06c50abe10d8265027e0aba0f3c235040e071c0c181e6808704fc006804284970a64125434b80660b4a199c02f026200ea0cbc32d032d086611e802904310cae13d82c68493088412443298656079218ec33303c90b2e0d98351058d079e0f382f30686091a164c05100b1012e025835284970ac4125425580a2094e121805884330a540ef4001800209520cec21903390936096859283d3023424041df83be07a20f2c1df03c9091e12382528497092c1644063849a018a163c24b0595092612582c6836b09240da41b3849206ca0d7c249035d06c612481b086370ca418d430d86520c32012c35500490c261aa8308860f0d74183431386ce0c4a17bc31d069d09561a58254804b0bdc01245b1848e16c20f5c211048207aa2ccc0510066019a166c24b05990d2610c834886af04f41ab42d384a216620f6c1e303d907c60f181f0849f093c169406584a20192033c25100cd0b5612782d480d7014401b817104a201aa2c8c2510b2116ce122805102aa0172235c24500b10d9613182aa80d309440344201849e00dc0b98590833b0774007804504020672177c1c305dd0a86150817e865b0d5419643498066003c022433f837a11aa0e9c36704960d9416441b9856a092c0b5829905910646128819103a606e20f3c1df03cd0bbe0c78196855b0a74156400180020cfc177433b86920cea197c367065d07ae0f181ea85fb078c17e4203840a0aac131819282470d6c19041218242080c0914597801e165a18ac35d06290c3e1b3830e8913078c244432786520c9a1a8c36d06630d4419845b1841a072c12945af821a1452188c35506210be61aa82f885430a841b245ad84a200cc2cc859102f300640bc41b9803606e20f7c1e3048207ba2d5c1e303dd07ae0c281ea868f0d241a342d7849e05d414082d68b530acc0a682bc8b4f04c408f45a5829e0af21abc21b06ad168e028805c869b054c1a645a1842e098c157459f86ce0d920b1c24b0532058c164459d84960a640b782c88b370a640b1859a86b70d741ad433986720af41aa835e866f039c08b432b866e0d74195459b84960ac416e834d0592122e1ad835d06d1011e019804683ff07fc1ad4357806a011a17dc34905f50a861b3831e824b00d41508124869b0b74180c2b105790bf6120818503d906b6121805c803f06b417e4015803e0052178c25505e20d320d6c357060106a60d6822903510bd619f82f48913090c0f74481811e020c244447f88fe120407c848a88ff03f407d847e8b330144032459784320122199c34305e70d7419b41ff86ba0d0a025c2f30665010e02581ff00851656096815901ce047a2c9c0e70296045a2c8c05100cd) (q (ReplayFast.packedGroup 6 0x1e405e844e80930f441e5807507a608e41e782950036012417e815508b20acc02b846e80930354100834903b6009c09583c9017a0f1a00dc3cd079e0f4c14a83d1079601e403a82fd0136006c22485b308a1006e17e83d3079e0a541e8809b079601d400d85b3048a0f441e5807507a60a5417e815508b20174048809906c1006e1e882fd08b60d2c00d804908c1035603283d4812f025c1d4406587960f4403c8075071a0ea403283cf048605540cb40498092073a05bc3cb07a201e403d843c80cb0f241e5815f056a0f4403d807903a60bf40328449087a0f4c13d8091089a07241ac80370b3e0a0c163845280cb0f2c15a83d100f6074c17e8065087e02dc22b8357004e11bc1e940b78796052c15a81d3058a0bf408c8163053204b407380b702f60dac1b6810f04460c4419884550b2a07ec06980d5002e007413c81b508b901961e580ed0796052c02882b507a201ec10382c505fa0f4c0ec802706ae019422041d3879601d41e841cd81ce04c41878313065e06f408d814303f203440da822303ed03b613d83d2811b03b4046410d809a04320e0c31f064a0c4c1a38247043e08740a341b18472074a0cbc02b00b5040610781ec81d7097c2d881cb032d03a618d80e9020203ac25d4193806a0dda0c2c21906860bcc161411783ae061204bc2430b4502360c98117012e02320c9c117091a020c24a41178932025c28340ff839a0702076c2a90139024e154830b0a1e13940498486815f06c420d409f8112045a009c0af0025013e16f809e804b013c01240e981fe03b205ec14b032502d605a80bd0479009607480248323064422941c9889a089422541c18392111a0d8c2db0831041608281a983520b941748434835310541718418820b10e421982e7082d03be076850b01de12fa076c0ed020a134208bc25b04ae098408b8366802b078c0f440138026005202ec22900b903160fc82ca817f08fc12740ab818a02fc0558236811b0234276416b8916092a04fc0dd013e0594150404b8382012a05bc2b502d5007e05b801e821f059c0874099846a0262025c2e5009505ae0b581b081b30a0406c4185830a06a20c3c1ef030d085e2cf81b907e5042e13f810a81ef05c407b41f78442051a0c9c0e7049a02e4182816d83ee07d41464125825a05640a580e702fe04940a3410384ea0322061c16d009a0ad40a781b080630ac414c803102de16741b4836b06b60c4415c82bf0206030a051c2650145041e03c83a48043006c0ea8020808301040c940f181e215f428a81070b1103c6078852101f6162a024c04908da11a40e38464818b031425c40b18162085c27e40bd815602f425540b58a0e153c05a84b0816311c427980b10a39031605f80b10981007e009801f0189069e23b81a7098908f62528507015e13e211dc0e70b0908de05b84ca842f0dbc2a440bf8992131c05f84b683e30b8c0e74187830e07c20ffc12d065503c607680f10a5507f610b829d05d60d9206dc13501b605fa0f4c213040902ee17180ba83cb00d41f941a78a4203bc28a40bb839207fc05d4197832e0d120c7c03507ed04f606380ad05f90496189831e819b04f409240a7825a05340738574803f007c0fe4015819a09ac053830305ea00520c0c23b031d027e16f8248813708dc0f44099840e060204ac2db03c9024611e8350811f09040d3408b81160244280808f0a4d024604480830ae1022e2a28531013213a2042c095010a0c0404580910a05025604f8315012a026c299409f89ce138c04f84ea810b020c0448084835f0b940b281ae84f708f40a9833e84e30d0c14341db8066165a00cc01904e105d600c834a81b305d400c80d881eb076c07a41e9840e09f2084c1e9021203c407d827a82f316440bc82d28217070c085433f852a166a099c13301c205fa16bc29d05d60b5a195c0e702b215da0f4c10903d203bc07c851e85df083417741cf8472073c1a842c3852a0b0a006c033001908260b5829904110216042856a841306e41b58311037b00bc07385a680cf01ec1e540658066019c0bc8064832b05d4034418f8412060c0de818f03290ca619485690a7e020c28c43298652140404584e88653021404a853080af009c02b428d861e1652059c26d051900a614a8029041604c405943158a82026429742fd87960f4417383d2809301240e1833e8093119c0df8462801b0034024406b803201aa024c21b00910b2e13f82ca8217042c10c4049827e0122093c29f024d067e11b81bf033d05a60a5815308bd04360b4810c84e300cc032425982ea1662108c051075d064e007803d0325031612c80c506cd07fe0ff82108363039c19481b8835f0ac4195410f86d20dac1b8831506220c9c0a1810f0235067e13f819f035e0b1a087c0cb02fd043615980e7029e0bf2085c1b1068103de01b806681eb09d40d440f381ea042c138810d01e6134a07ac0f701ea148c07e850a81eb03d4087851281ef12ec25f80f7098509c608584d101f61372085c111021603e42c0404b84e20374025447788ee041407c857c88ef136c07684d4812f021c04b853488eb11d423b84c501ea145223bc10b01e6135223ac52509be03e42c1446f829e077a0e7c361068e0862031c04d006205a403141ab848a06840e781aa86ab04bc04080e70a6d06c6197859f03610c0627e851b011e) (ReplayFast.packedGroup 6 0x13400e8255085e01ec1c38103004610940c5841d0136079c0c180fd0222143200cc01908120014026801d003e063c021401f829604b407385830a72142c2ba82eb055210ec2bf820901120e8c09f83c4803300640138005009a007403a800d00a2007c015807b0076100c1be82070586008419b82f3080209c41ff403b803a0134002801900ea003400f802b052e01ec1a9859902ae00e40288027056611bc1c08021066e05d42148421009e067c1758430803f0074026801900ea003402881ad00b900361d6800d00e10066026806700c900361598027005611bc1d84005803a003411c8005009a054c00c840701320f6403d801f01ba0df403a83ad007605840bf8321064a0bcc1a385b107fa01e41c98349004e00ac1618402803f03740b282a1035d006600e800500f60df403c839302ea018a006c409000b013400e8005001a10e4028801f07ca01e41d18019008301ec1c3401f8086063c1a58017006603740ad814b025a039c0bf807b063e0e1c1878313065e0a0c08d8143085603440e281b303e60702006c005009a007403c801f0402016c006805107ae0fd41c8807b00660d2c1bd8283002e0fbc0e2804b03e20fb419c83f0801b08e40a6806f00b60acc096807d001a0e8406e817f06420c941ad834701220af413985b1073a0a3c1cc81eb072d0036041829d00fe00cc0738251001a0a0c1e18355010211e429e80410125020e073812d0566053411c807b01ba05fc18f8321061e0d6c08d8091057a02041478215070200341df407d81ce01bc1c783e3006601ec1bc800d05060eec1ee8133038a0c7c0b681c080b7065412c805a809f0e3c10a83de803f001400e804d00f201bc0a6823905da013c09680e700fa155428a853d03720da41b8810f06b60c9c127817f096a020c00f404f800a0074026807900de0acc0a6809707420e941c8807b006e0ddc043806b05a60a0c095838f002e0e6c02781c50189025e0028033003a00d40bc809680df055c0ac815b02be01bc2cc83a480df08041c8825907ad00160568004802701bc00e4005803a01c4055800502ae056406683aa800b0edc1da81690156013405a8035075604b407380b703fe029c2a88509059e05542bc855d019212cc13b8005034a004a05bc03507560a9409f8215074e0ec40998123012102d60268035075604b4073857d027e0e9c07085668157013400e82ed015602b403c838b006a0eac0bd823a815b01d400e40ab82ba057c1dc4099826e0e4c01a812d07cd025e03d837a810f0e4401b812680ff01ec1c2407d80f20e9401a85ad00f60e22038c0790715016e03d8376809b05f4026801d05c20b9c21d810505ae016a036c05104b200641c4404d803a0b9c1f2804d00b70074173805a80c701d41d6405b80ea0eda026c01d05ce102402d8201009a007417380e707ed018603c839080b7013400e82e10816039c1fc8035020d013600e82e705c2013421d405780f20e4a026c2010a5a0074173810507ee02041e282af008701e41d1403b881608041f3401d803a105402183b3040210141f980e7007604f40d4810502aa0b5c0be852d07c202a404083c104ca158427d809f095900ee00e841500860ecc202820107e6039c01d804d08660bac16b85550a7a032c1f0404d81ba03941f08195070500ee00e841500860ecc202843504020fcc0ac80e70566016c02b8375024a05fc10f831f06420c8c1878313060e0d6c17c811b028602442d482bf085a0a3c148829304d2090c10982150b560e7c1178027005e06f4219811303ea0a6c0a8803b05e2021c17f807e8087101421a8043020a01340f2807c809b010c16c815d053a0134159806100b6046407381bb02fa051c18c82fb0abe018c0bb82d1002e035a021c15d009a0acc02d805700da0e7c0f280e7024a01c40a38383062e0c4c184831106b2046c048842d08e60854021828f0782020c08a407d80da0e7a032c0650635017614b802d01e5016e0a9843480af04b402d83f2803b105421b843505ba054c02b812b00ba006c064840504da01f41e0801d04ea108c05f83590276085a00ec437082a10140af843505ba04ac17684330132039406e838307c2007404b83f302f608242d6839e8133054c04c407d886e10540af826d086a0b740a9807d084609d4176843301c20266283856701f6030203ec15f05ba054c05f835906c6167c19381b901b60fcc0f2807d07c1017602e80a902a9025e09c807d844a0e7c03683b280cf11d415280f280cb03a4077405b826e00d41cf4057886e105421a82dd00b6006c05a8057026a01f406f84fc80b7105421b843505ba016c1f9806501e2069c14b802b073e04dc09085590a8615bc06583e100da05c41d9406580ae0bb404282890191016e02d815700ba052420a8437025a10d416e814506e20c9c0bf840501ce15f428485370106015a02ec0c7015a006a02dc41503fe101202bc3c101460bb200ec1e1003a034a024c0ab045a03f4118401b87a201241e78207046a006c03283cb00f6111405b805b0b3205cc220812d0886039c0a583d302aa0a5402b80b880b7006c1e881d300ce10fa00dc01b00930f441e5807502aa025a00dc3d107a608e417e83cf052a0f2c03c807501aa006c024844900a20804226805d004e11ac2288155089e016c0e78229037e064202ec12d07a2))) (q (q (ReplayFast.packedGroup 5 0xef400e84190472002c20b8105011a002401f803d00220a8c1538297023a00540c6800f081a0834075400f801e017c0cd80ff0115004609f83bd011a00fc20b82390022006400fc295042a104a00cc13f077a0c74154809d001e0dfc07185650a0a03e42664011882e04fc1de821b081a099c10681cb04be16c404e808b068a002401f8011065a061c1778199082610440c181d1081d002e002801904c60a9c12e813f0256086c16a801d0832002c013802b08260a54161833d061a0b341fd400b800a103420c801d01e6061c2098189052a002c011840f0302007c2088021075d002e20683bd06fe0044005847f0939008e07a8154803f06040e3818300e610442c781d506fd0066002813f077a0b5400e809d007e00641d7801f004602bc14e80428047007400282d5027e0ef404e803f00320ebc00f8035083201cc1bf819d081a0834011841b053a0102011c239053200c40b780b30361007e20c82d905d6106c06183fa8033001410d82d50832007412a859908260a5c0ab829501e6052400c82d905d6106c0b5809480330aac18e829d015d005e09f80a2801b01dc1bf4005800a005c00e801f009a01d40064005802e009c00f801902920014026801d02aa01540298033008a0acc0ef8023005a01840f18251040200dc15b82d30466078c109829f040a06dc08181a2804700e4015802307e101161f3803500ad00ce00c801702aa009c00f8149000a013400e803300ae00ac081829708060ffc13d81e7081607f41fe4033804e08e4159807903be01ec0138033070200ac1bb403382b2039c159812d019209b415f835906be0d8c18783130b3e0c24193811b0286092c126817f01960a3c02780d900da0e9200bc01d00ea005c03c800500660ee41c5829d05d6010e01a8041845606ea019c019003a01e40028285009a010410082eb034e05540548033072205041c9826501ce12d42c38515013e14f2019c041053a001417582510066095410d82af052e01140fe80110592008411382028083007400b805100f601e400f804d074a0e2412a834908d610c420f8427052a026a00bc01d00f201d400b8041006a09541c54041803a007c158807b00f201d411c8005009a008c14a834d06b200d40c9859f0716008403580370b220e6c1c7803b82ae0b1a011c0350739005e00e801f047200640a4804d002e166c0a2828f06d20d6c127826d0092006e064801a802f007403d807900ea0014026837b07560e44010817506920d2c12a83ef07ae0fac00b810b07e1007e00e804300320554002804d003a02b41db801f004e00ac2178103084a079c20e80230081007e00c8155000a) (ReplayFast.packedGroup 4 0x83c20c8239004e00b403b837f00020084208800306820d6417b8287081a103c0f58337022e0a3c0a482ba80070c3c189859f000e0fa409880030496106c1fd82d7029e039c1ed81cd0236033c0a14007853e080401b80f7083604a41ed835d0075000620c807706fe105c0038341068a167c00083e9053e080401b80f7083604a414183db06ba055c163841080030be410780010665001e20b820f083208e408085b103ba0714206840f0822068404740018612000c098820f047200041b0834707f616c40ee82cd081a047c207400382ae01a41ed816707f500062cf831306220c24017813106e6092c20d83fb032a0acc0a7834f01ce00940de83db057e0a44149811b0286044c14d826f000e0294001800080170014004801307290026008800b0012001410d82d50832007400a800f027a0b640578155055a0a740d582970b42028200ac00507f50046004800504360b5420c801d020a0fec007c00f047204341a783af06c2011c19d802700560b0c209400f851e007a005c005003a106410d80090822003c20b8011075e071408282d50472002c084828f021a0fea005c027001500460e280470056104c0f883fa801f0014208800505aa002400e8017077a04bc0428263081a070c194828b0162006a005c02b030a104a004c005027e)) (q (ReplayFast.packedGroup 2 0x414057820107f60fa4159814f005204c409e841302aa084c121822f051e016401382cd06120d7c160826d01910006002801d00120e54006801d000a00241ca800b075e08440008007041e1064235840f07f6053c05d84170042000c208400788320cd4105825308250006002800b04220ebc00e8009072a) (ReplayFast.packedGroup 0 0x1d000a106411c8009072a002c1d782110002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10461 : (runProg 5 (evenMask 217) (s10461,get4 s10461 0) p10461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h26 h70 h78 h81 h88 h90 h93 h96 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u80 := (R u16 Z777 16)
  have u17 := (R u81 Z830 81)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u60 := (R u124 Z3052 124)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s10461 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u107 Z2239 107),(R (R u81 Z4526 81) u93 93),(R (R u1 Z18 1) u17 17)⟩,⟨Z941,Z2822,Z6762,Z941⟩,⟨(R u26 Z1319 26),Z3517,(R (R Z7428 u82 82) u88 88),(R u26 Z1319 26)⟩,⟨Z1731,(R u81 Z4026 81),(R Z7703 u89 89),Z1731⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R u45 Z2309 45),(R u81 Z4626 81),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1008,(R u107 Z3044 107),(R (R (R Z6934 u70 70) u82 82) u88 88),Z1008⟩,⟨(R (R Z1407 u83 83) u89 89),Z3615,(R Z7452 u82 82),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u109 Z1918 109),(R u81 Z4106 81),(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩,⟨⟨Z611,(R u109 Z2360 109),Z4801,Z611⟩,⟨Z1109,Z3183,(R Z7198 u82 82),Z1109⟩,⟨(R (R Z1460 u90 90) u96 96),Z3758,(R Z7526 u83 83),(R (R Z1460 u90 90) u96 96)⟩,⟨Z2052,(R (R u81 Z4294 81) u112 112),Z2052,Z2052⟩⟩,⟨⟨Z724,(R Z2650 u60 60),(R Z5456 u93 93),Z724⟩,⟨Z1219,Z3274,Z7292,Z1219⟩,⟨Z1577,Z3878,(R (R Z7638 u88 88) u89 89),Z1577⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R u81 Z4402 81) u112 112),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩⟩,⟨⟨⟨Z141,(R u43 Z2244 43),(R (R (R u81 Z4546 81) u93 93) u126 126),Z141⟩,⟨Z993,Z2877,(R Z6788 u82 82),Z993⟩,⟨(R u26 Z1323 26),Z3566,(R (R Z7434 u82 82) u89 89),(R u26 Z1323 26)⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),(R u81 Z4046 81),(R Z7732 u89 89),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u26 Z475 26),(R u109 Z2315 109),(R u81 Z4650 81),(R u26 Z475 26)⟩,⟨Z1095,(R u124 Z3096 124),(R (R Z6962 u70 70) u85 85),Z1095⟩,⟨(R (R Z1412 u83 83) u89 89),Z3620,(R Z7484 u82 82),(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z1992 u70 70),(R u81 Z4194 81),(R Z1992 u70 70),(R Z1992 u70 70)⟩⟩,⟨⟨(R Z616 u80 80),(R u45 (R u43 Z2393 43) 45),Z4922,(R Z616 u80 80)⟩,⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88),Z3234,(R Z7223 u85 85),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88)⟩,⟨Z1519,Z3763,(R (R Z7568 u85 85) u88 88),Z1519⟩,⟨Z2063,(R (R u81 Z4326 81) u93 93),Z2063,Z2063⟩⟩,⟨⟨(R Z774 u80 80),(R u49 Z2688 49),Z5481,(R Z774 u80 80)⟩,⟨Z1266,Z3284,(R (R Z7405 u82 82) u83 83),Z1266⟩,⟨Z1584,Z3882,(R Z7646 u88 88),Z1584⟩,⟨Z2178,(R (R u81 Z4474 81) u96 96),Z2178,Z2178⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u107 Z2270 107),(R (R u81 Z4562 81) u96 96),(R (R Z190 u66 66) u67 67)⟩,⟨Z998,(R u26 Z2953 26),(R (R Z6795 u83 83) u89 89),Z998⟩,⟨(R u26 Z1327 26),Z3575,(R (R Z7440 u82 82) u89 89),(R u26 Z1327 26)⟩,⟨(R u107 Z1815 107),(R u81 Z4074 81),(R u107 Z1815 107),(R u107 Z1815 107)⟩⟩,⟨⟨(R u43 Z531 43),(R u109 Z2327 109),(R u81 Z4690 81),(R u43 Z531 43)⟩,⟨Z1099,(R u45 Z3108 45),(R (R Z6981 u70 70) u88 88),Z1099⟩,⟨(R u26 Z1416 26),Z3684,(R (R Z7506 u83 83) u88 88),(R u26 Z1416 26)⟩,⟨Z2020,(R u81 Z4230 81),Z2020,Z2020⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R u109 (R u107 Z2421 107) 109),Z4958,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1161,Z3252,(R Z7239 u89 89),Z1161⟩,⟨Z1528,Z3830,(R (R Z7578 u85 85) u89 89),Z1528⟩,⟨Z2079,(R (R u81 Z4350 81) u112 112),Z2079,Z2079⟩⟩,⟨⟨(R u16 Z785 16),Z2748,(R (R Z6296 u82 82) u83 83),(R u16 Z785 16)⟩,⟨(R u26 Z1311 26),Z3328,(R (R (R Z7412 u82 82) u85 85) u89 89),(R u26 Z1311 26)⟩,⟨Z1615,Z3886,(R Z7673 u88 88),Z1615⟩,⟨Z2205,(R u81 Z4490 81),Z2205,Z2205⟩⟩⟩,⟨⟨⟨Z334,(R u107 Z2277 107),(R (R (R u81 Z4582 81) u96 96) u126 126),Z334⟩,⟨Z1002,(R u43 Z3018 43),(R Z6828 u88 88),Z1002⟩,⟨Z1360,Z3595,(R Z7447 u82 82),Z1360⟩,⟨Z1863,(R u81 Z4090 81),Z1863,Z1863⟩⟩,⟨⟨Z565,(R u45 Z2332 45),(R (R u81 Z4714 81) u126 126),Z565⟩,⟨Z1103,Z3179,(R (R Z7190 u82 82) u88 88),Z1103⟩,⟨Z1447,Z3710,(R (R Z7513 u83 83) u89 89),Z1447⟩,⟨Z2044,(R u81 Z4250 81),Z2044,Z2044⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R u49 Z2529 49),(R Z5211 u93 93),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R (R Z1198 u85 85) u88 88),Z3264,Z7255,(R (R Z1198 u85 85) u88 88)⟩,⟨Z1573,Z3873,(R Z7596 u85 85),Z1573⟩,⟨Z2088,(R (R u81 Z4378 81) u93 93),Z2088,Z2088⟩⟩,⟨⟨(R u16 Z796 16),Z2787,(R (R Z6358 u83 83) u89 89),(R u16 Z796 16)⟩,⟨(R u26 Z1315 26),Z3434,(R (R Z7422 u82 82) u85 85),(R u26 Z1315 26)⟩,⟨(R (R Z1620 u93 93) u96 96),(R u81 Z3994 81),(R Z7694 u89 89),(R (R Z1620 u93 93) u96 96)⟩,⟨(R u43 Z2222 43),(R u81 Z4510 81),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u107 Z2240 107),(R (R u81 Z4530 81) u93 93),(R u1 Z38 1)⟩,⟨Z990,(R (R Z2834 u115 115) u117 117),(R (R Z6779 u82 82) u83 83),Z990⟩,⟨(R u26 Z1320 26),Z3524,(R (R Z7429 u82 82) u88 88),(R u26 Z1320 26)⟩,⟨Z1742,(R (R u81 Z4030 81) u112 112),(R Z7704 u89 89),Z1742⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R u45 Z2310 45),(R (R u81 Z4630 81) u112 112),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u88 88),(R u124 Z3082 124),(R (R Z6937 u70 70) u82 82),(R (R (R Z1037 u82 82) u83 83) u88 88)⟩,⟨(R (R Z1408 u83 83) u89 89),Z3616,(R Z7459 u82 82),(R (R Z1408 u83 83) u89 89)⟩,⟨(R (R (R Z1939 u69 69) u97 97) u117 117),(R (R u81 Z4114 81) u126 126),(R (R (R Z1939 u69 69) u97 97) u117 117),(R (R (R Z1939 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R Z612 u80 80),(R u109 (R u78 Z2362 78) 109),(R Z4802 u93 93),(R Z612 u80 80)⟩,⟨Z1112,Z3184,(R Z7200 u82 82),Z1112⟩,⟨Z1487,Z3759,(R Z7530 u83 83),Z1487⟩,⟨Z2054,(R u81 Z4298 81),Z2054,Z2054⟩⟩,⟨⟨Z750,(R u124 Z2671 124),Z5473,Z750⟩,⟨Z1220,Z3278,(R (R (R Z7399 u82 82) u83 83) u88 88),Z1220⟩,⟨Z1579,Z3879,(R (R Z7639 u88 88) u89 89),Z1579⟩,⟨(R u109 (R u107 Z2129 107) 109),(R u81 Z4406 81),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩⟩,⟨⟨⟨Z160,(R u43 Z2246 43),(R (R u81 Z4550 81) u93 93),Z160⟩,⟨Z994,Z2878,(R Z6791 u82 82),Z994⟩,⟨(R u26 Z1324 26),Z3569,(R (R Z7435 u82 82) u89 89),(R u26 Z1324 26)⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),(R u81 Z4054 81),Z7768,(R (R (R Z1782 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u78 Z498 78),(R u109 Z2316 109),(R (R u81 Z4666 81) u126 126),(R u78 Z498 78)⟩,⟨Z1096,(R u124 Z3099 124),(R (R Z6970 u70 70) u85 85),Z1096⟩,⟨Z1413,Z3653,(R Z7488 u82 82),Z1413⟩,⟨(R Z1993 u70 70),(R u81 Z4206 81),(R Z1993 u70 70),(R Z1993 u70 70)⟩⟩,⟨⟨(R Z617 u80 80),(R u45 (R u43 Z2394 43) 45),Z4952,(R Z617 u80 80)⟩,⟨Z1149,Z3235,(R Z7234 u88 88),Z1149⟩,⟨(R u26 Z1520 26),Z3773,(R (R Z7569 u85 85) u88 88),(R u26 Z1520 26)⟩,⟨Z2066,(R (R u81 Z4330 81) u96 96),Z2066,Z2066⟩⟩,⟨⟨Z776,(R u49 Z2694 49),(R Z5483 u112 112),Z776⟩,⟨(R u26 Z1308 26),(R u124 Z3295 124),(R (R Z7406 u82 82) u83 83),(R u26 Z1308 26)⟩,⟨Z1585,Z3883,(R Z7647 u88 88),Z1585⟩,⟨Z2202,(R u81 Z4478 81),Z2202,Z2202⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u124 (R u107 Z2271 107) 124),(R (R u81 Z4566 81) u96 96),(R u1 Z200 1)⟩,⟨Z999,(R u26 Z2964 26),(R Z6801 u83 83),Z999⟩,⟨(R u26 Z1328 26),Z3589,(R (R Z7442 u82 82) u89 89),(R u26 Z1328 26)⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R u81 Z4078 81) u93 93),(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R u107 Z545 107),(R u109 Z2328 109),(R (R u81 Z4694 81) u112 112),(R u107 Z545 107)⟩,⟨Z1100,(R u45 Z3115 45),(R (R Z6982 u70 70) u89 89),Z1100⟩,⟨Z1418,Z3686,(R (R Z7507 u83 83) u88 88),Z1418⟩,⟨Z2021,(R (R u81 Z4234 81) u112 112),Z2021,Z2021⟩⟩,⟨⟨(R u78 Z703 78),Z2456,Z4959,(R u78 Z703 78)⟩,⟨(R (R (R Z1195 u83 83) u85 85) u88 88),Z3258,(R Z7246 u89 89),(R (R (R Z1195 u83 83) u85 85) u88 88)⟩,⟨(R u26 Z1532 26),Z3831,(R (R Z7584 u85 85) u89 89),(R u26 Z1532 26)⟩,⟨Z2082,(R (R u81 Z4362 81) u126 126),Z2082,Z2082⟩⟩,⟨⟨(R u16 Z786 16),Z2749,(R (R Z6304 u82 82) u88 88),(R u16 Z786 16)⟩,⟨(R u26 Z1312 26),Z3337,(R (R Z7413 u82 82) u85 85),(R u26 Z1312 26)⟩,⟨Z1617,(R (R u81 Z3935 81) u96 96),(R Z7683 u88 88),Z1617⟩,⟨(R u43 Z2212 43),(R (R u81 Z4494 81) u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩⟩,⟨⟨⟨Z335,(R u124 (R u107 Z2278 107) 124),(R (R u81 Z4586 81) u96 96),Z335⟩,⟨Z1004,(R u43 Z3019 43),(R Z6834 u89 89),Z1004⟩,⟨Z1381,Z3596,(R Z7448 u82 82),Z1381⟩,⟨Z1870,(R u81 Z4094 81),Z1870,Z1870⟩⟩,⟨⟨Z589,(R u45 Z2334 45),(R (R u81 Z4730 81) u126 126),Z589⟩,⟨Z1106,Z3180,(R (R Z7191 u82 82) u89 89),Z1106⟩,⟨(R u124 Z1448 124),Z3713,(R (R Z7517 u83 83) u89 89),(R u124 Z1448 124)⟩,⟨Z2049,(R u81 Z4258 81),Z2049,Z2049⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R u49 Z2579 49),Z5214,(R (R u78 Z720 78) u80 80)⟩,⟨Z1206,Z3267,Z7256,Z1206⟩,⟨Z1574,Z3874,(R Z7628 u85 85),Z1574⟩,⟨Z2091,(R (R u81 Z4382 81) u96 96),Z2091,Z2091⟩⟩,⟨⟨(R u16 Z797 16),Z2796,(R Z6384 u83 83),(R u16 Z797 16)⟩,⟨(R u26 Z1316 26),Z3465,(R (R (R Z7423 u82 82) u88 88) u89 89),(R u26 Z1316 26)⟩,⟨(R (R Z1621 u93 93) u96 96),(R u81 Z4002 81),(R Z7695 u89 89),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u43 Z2223 43),(R (R (R u81 Z4514 81) u93 93) u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u107 Z2241 107),(R (R (R u81 Z4534 81) u93 93) u112 112),(R u1 Z41 1)⟩,⟨Z991,Z2840,(R (R Z6781 u82 82) u88 88),Z991⟩,⟨(R u26 Z1321 26),Z3563,(R (R Z7432 u82 82) u88 88),(R u26 Z1321 26)⟩,⟨Z1768,(R u81 Z4034 81),(R Z7711 u89 89),Z1768⟩⟩,⟨⟨Z429,(R u45 Z2311 45),(R (R u81 Z4642 81) u126 126),Z429⟩,⟨Z1056,(R u124 Z3091 124),(R (R Z6945 u70 70) u82 82),Z1056⟩,⟨(R Z1409 u89 89),Z3618,(R Z7460 u82 82),(R Z1409 u89 89)⟩,⟨Z1943,(R u81 Z4118 81),Z1943,Z1943⟩⟩,⟨⟨(R Z613 u80 80),(R u109 (R u78 Z2364 78) 109),Z4812,(R Z613 u80 80)⟩,⟨Z1114,Z3211,(R Z7201 u82 82),Z1114⟩,⟨Z1488,Z3760,(R Z7552 u83 83),Z1488⟩,⟨Z2057,(R (R u81 Z4306 81) u126 126),Z2057,Z2057⟩⟩,⟨⟨(R Z772 u80 80),(R u124 Z2672 124),Z5474,(R Z772 u80 80)⟩,⟨Z1221,Z3279,(R (R (R Z7400 u82 82) u83 83) u89 89),Z1221⟩,⟨Z1581,Z3880,(R (R Z7641 u88 88) u89 89),Z1581⟩,⟨Z2176,(R (R u81 Z4414 81) u126 126),Z2176,Z2176⟩⟩⟩,⟨⟨⟨Z184,(R u43 Z2247 43),(R (R u81 Z4554 81) u96 96),Z184⟩,⟨Z995,(R Z2892 u88 88),(R Z6792 u82 82),Z995⟩,⟨(R u26 Z1325 26),Z3570,(R (R Z7437 u82 82) u89 89),(R u26 Z1325 26)⟩,⟨Z1784,(R u81 Z4062 81),Z7796,Z1784⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),(R u109 Z2317 109),(R (R u81 Z4674 81) u112 112),(R (R (R Z509 u66 66) u73 73) u90 90)⟩,⟨Z1097,(R u124 Z3101 124),(R (R (R Z6971 u70 70) u88 88) u89 89),Z1097⟩,⟨(R u26 Z1414 26),Z3654,(R (R (R Z7501 u83 83) u88 88) u89 89),(R u26 Z1414 26)⟩,⟨(R Z1995 u70 70),(R (R u81 Z4210 81) u93 93),(R Z1995 u70 70),(R Z1995 u70 70)⟩⟩,⟨⟨(R u45 Z634 45),(R u45 (R u43 Z2395 43) 45),Z4954,(R u45 Z634 45)⟩,⟨Z1152,Z3236,(R Z7236 u88 88),Z1152⟩,⟨Z1523,Z3774,(R (R Z7576 u85 85) u88 88),Z1523⟩,⟨Z2069,(R u81 Z4334 81),Z2069,Z2069⟩⟩,⟨⟨(R u16 Z783 16),Z2734,(R Z5489 u112 112),(R u16 Z783 16)⟩,⟨(R u26 Z1309 26),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R Z7410 u82 82) u83 83),(R u26 Z1309 26)⟩,⟨Z1588,Z3884,(R Z7648 u88 88),Z1588⟩,⟨Z2203,(R u81 Z4482 81),Z2203,Z2203⟩⟩⟩,⟨⟨⟨Z270,(R u107 Z2272 107),(R (R (R u81 Z4570 81) u96 96) u112 112),Z270⟩,⟨Z1000,(R u26 Z2965 26),(R Z6805 u83 83),Z1000⟩,⟨(R u26 Z1329 26),Z3591,(R (R Z7443 u82 82) u89 89),(R u26 Z1329 26)⟩,⟨Z1858,(R (R u81 Z4082 81) u96 96),Z1858,Z1858⟩⟩,⟨⟨(R u107 Z548 107),(R u45 Z2330 45),(R (R (R u81 Z4702 81) u112 112) u126 126),(R u107 Z548 107)⟩,⟨Z1101,(R u45 Z3121 45),(R (R Z6991 u70 70) u89 89),Z1101⟩,⟨(R u26 Z1424 26),Z3707,(R (R Z7511 u83 83) u88 88),(R u26 Z1424 26)⟩,⟨Z2022,(R u81 Z4238 81),Z2022,Z2022⟩⟩,⟨⟨(R u78 Z716 78),(R u49 (R Z2505 u17 17) 49),Z5208,(R u78 Z716 78)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u88 88),Z3260,(R Z7247 u89 89),(R (R (R Z1196 u83 83) u85 85) u88 88)⟩,⟨(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),Z3861,(R (R Z7587 u85 85) u89 89),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126)⟩,⟨Z2085,(R u81 Z4366 81),Z2085,Z2085⟩⟩,⟨⟨(R u16 Z787 16),Z2776,(R Z6332 u82 82),(R u16 Z787 16)⟩,⟨(R u26 Z1313 26),Z3378,(R (R Z7414 u82 82) u85 85),(R u26 Z1313 26)⟩,⟨Z1618,(R (R u81 Z3955 81) u112 112),(R Z7688 u89 89),Z1618⟩,⟨(R u43 Z2213 43),(R u81 Z4498 81),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩⟩,⟨⟨⟨Z336,(R u45 Z2300 45),(R (R u81 Z4614 81) u126 126),Z336⟩,⟨Z1005,(R u124 (R u107 Z3031 107) 124),(R Z6837 u89 89),Z1005⟩,⟨Z1382,Z3613,(R Z7449 u82 82),Z1382⟩,⟨Z1888,(R u81 Z4098 81),Z1888,Z1888⟩⟩,⟨⟨Z599,(R u45 Z2335 45),Z4736,Z599⟩,⟨Z1107,Z3181,(R Z7192 u82 82),Z1107⟩,⟨(R u124 Z1449 124),Z3715,(R (R Z7521 u83 83) u89 89),(R u124 Z1449 124)⟩,⟨Z2050,(R (R u81 Z4274 81) u96 96),Z2050,Z2050⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z2628,Z5215,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1210,Z3268,Z7263,Z1210⟩,⟨Z1575,Z3875,(R (R Z7633 u88 88) u89 89),Z1575⟩,⟨Z2094,(R u81 Z4394 81),Z2094,Z2094⟩⟩,⟨⟨(R u26 Z894 26),Z2797,(R Z6476 u88 88),(R u26 Z894 26)⟩,⟨(R u26 Z1317 26),Z3488,(R (R Z7424 u82 82) u88 88),(R u26 Z1317 26)⟩,⟨(R u16 Z1645 16),(R (R u81 Z4006 81) u93 93),(R Z7696 u89 89),(R u16 Z1645 16)⟩,⟨(R u43 Z2224 43),(R (R u81 Z4518 81) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u43 Z2243 43),(R (R u81 Z4538 81) u93 93),(R u1 Z91 1)⟩,⟨Z992,Z2864,(R (R Z6782 u82 82) u89 89),Z992⟩,⟨(R u26 Z1322 26),Z3564,(R (R Z7433 u82 82) u88 88),(R u26 Z1322 26)⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R u81 Z4042 81) u126 126),(R Z7726 u89 89),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z459,(R u109 Z2314 109),(R u81 Z4646 81),Z459⟩,⟨(R Z1065 u17 17),(R u124 Z3093 124),(R (R (R Z6959 u70 70) u85 85) u88 88),(R Z1065 u17 17)⟩,⟨(R (R Z1410 u83 83) u89 89),Z3619,(R Z7474 u82 82),(R (R Z1410 u83 83) u89 89)⟩,⟨(R Z1991 u70 70),(R u81 Z4190 81),(R Z1991 u70 70),(R Z1991 u70 70)⟩⟩,⟨⟨(R Z614 u80 80),(R u45 (R u43 Z2383 43) 45),(R Z4860 u96 96),(R Z614 u80 80)⟩,⟨(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88),Z3232,(R (R Z7215 u85 85) u88 88),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88)⟩,⟨Z1489,Z3762,(R (R (R Z7567 u85 85) u88 88) u89 89),Z1489⟩,⟨Z2060,(R u81 Z4322 81),Z2060,Z2060⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z2677 u114 114) u115 115),(R Z5476 u112 112),(R Z773 u80 80)⟩,⟨(R u26 Z1255 26),Z3280,(R (R Z7401 u82 82) u83 83),(R u26 Z1255 26)⟩,⟨Z1583,Z3881,(R (R Z7642 u88 88) u89 89),Z1583⟩,⟨Z2177,(R (R u81 Z4470 81) u93 93),Z2177,Z2177⟩⟩⟩,⟨⟨⟨Z185,(R u43 Z2249 43),(R (R u81 Z4558 81) u96 96),Z185⟩,⟨Z996,Z2946,(R (R Z6794 u83 83) u88 88),Z996⟩,⟨(R u26 Z1326 26),Z3572,(R (R Z7439 u82 82) u89 89),(R u26 Z1326 26)⟩,⟨(R u43 Z1789 43),(R u81 Z4066 81),Z7821,(R u43 Z1789 43)⟩⟩,⟨⟨(R u43 Z522 43),(R u109 Z2326 109),(R (R u81 Z4686 81) u126 126),(R u43 Z522 43)⟩,⟨Z1098,(R u124 Z3103 124),(R (R Z6973 u70 70) u88 88),Z1098⟩,⟨(R u26 Z1415 26),Z3680,(R (R Z7502 u83 83) u88 88),(R u26 Z1415 26)⟩,⟨Z2017,(R (R u81 Z4214 81) u96 96),Z2017,Z2017⟩⟩,⟨⟨(R u45 Z637 45),(R u109 (R u107 Z2420 107) 109),(R Z4955 u93 93),(R u45 Z637 45)⟩,⟨Z1160,Z3246,(R Z7238 u89 89),Z1160⟩,⟨(R u26 Z1526 26),Z3800,(R (R Z7577 u85 85) u88 88),(R u26 Z1526 26)⟩,⟨Z2078,(R u81 Z4346 81),Z2078,Z2078⟩⟩,⟨⟨(R u16 Z784 16),Z2736,(R (R Z5716 u93 93) u96 96),(R u16 Z784 16)⟩,⟨(R u26 Z1310 26),Z3325,(R (R (R Z7411 u82 82) u85 85) u88 88),(R u26 Z1310 26)⟩,⟨Z1591,Z3885,(R Z7651 u88 88),Z1591⟩,⟨Z2204,(R u81 Z4486 81),Z2204,Z2204⟩⟩⟩,⟨⟨⟨Z300,(R u124 (R u107 Z2276 107) 124),(R (R u81 Z4574 81) u96 96),Z300⟩,⟨Z1001,(R (R (R (R Z2997 u90 90) u114 114) u121 121) u126 126),(R Z6824 u88 88),Z1001⟩,⟨(R u26 Z1330 26),Z3593,(R Z7444 u82 82),(R u26 Z1330 26)⟩,⟨Z1862,(R u81 Z4086 81),Z1862,Z1862⟩⟩,⟨⟨(R u107 Z557 107),(R u45 Z2331 45),(R (R u81 Z4706 81) u112 112),(R u107 Z557 107)⟩,⟨Z1102,(R (R (R (R Z3153 u93 93) u117 117) u121 121) u126 126),(R (R Z7189 u82 82) u85 85),Z1102⟩,⟨(R u26 Z1425 26),Z3708,(R (R Z7512 u83 83) u89 89),(R u26 Z1425 26)⟩,⟨Z2035,(R (R u81 Z4246 81) u126 126),Z2035,Z2035⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R u49 Z2526 49),Z5210,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u88 88),Z3262,Z7248,(R (R (R Z1197 u83 83) u85 85) u88 88)⟩,⟨Z1572,Z3866,(R Z7593 u85 85),Z1572⟩,⟨Z2087,(R u81 Z4374 81),Z2087,Z2087⟩⟩,⟨⟨(R u16 Z795 16),(R (R (R Z2781 u114 114) u117 117) u126 126),(R (R Z6356 u83 83) u88 88),(R u16 Z795 16)⟩,⟨(R u26 Z1314 26),Z3405,(R (R Z7421 u82 82) u85 85),(R u26 Z1314 26)⟩,⟨(R (R Z1619 u93 93) u96 96),(R u81 Z3974 81),(R Z7689 u89 89),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u43 Z2214 43),(R (R u81 Z4506 81) u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩⟩,⟨⟨⟨(R u16 Z367 16),(R u45 Z2301 45),(R u81 Z4618 81),(R u16 Z367 16)⟩,⟨Z1007,(R u124 (R u107 Z3035 107) 124),(R (R (R Z6933 u70 70) u82 82) u85 85),Z1007⟩,⟨Z1383,Z3614,(R Z7451 u82 82),Z1383⟩,⟨(R u45 Z1892 45),(R (R u81 Z4102 81) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩⟩,⟨⟨Z605,(R u45 Z2337 45),Z4769,Z605⟩,⟨Z1108,Z3182,(R Z7193 u82 82),Z1108⟩,⟨(R u124 Z1459 124),Z3756,(R Z7525 u83 83),(R u124 Z1459 124)⟩,⟨Z2051,(R u81 Z4290 81),Z2051,Z2051⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z2647,(R (R Z5266 u93 93) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1212,Z3273,Z7264,Z1212⟩,⟨Z1576,Z3876,(R (R Z7635 u88 88) u89 89),Z1576⟩,⟨(R u45 (R u43 Z2103 43) 45),(R u81 Z4398 81),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R Z906 u17 17),Z2807,(R Z6749 u82 82),(R Z906 u17 17)⟩,⟨(R u26 Z1318 26),Z3496,(R (R Z7425 u82 82) u88 88),(R u26 Z1318 26)⟩,⟨Z1647,(R (R u81 Z4010 81) u96 96),(R Z7700 u89 89),Z1647⟩,⟨(R u107 Z2230 107),(R (R u81 Z4522 81) u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10461 ok10461)
