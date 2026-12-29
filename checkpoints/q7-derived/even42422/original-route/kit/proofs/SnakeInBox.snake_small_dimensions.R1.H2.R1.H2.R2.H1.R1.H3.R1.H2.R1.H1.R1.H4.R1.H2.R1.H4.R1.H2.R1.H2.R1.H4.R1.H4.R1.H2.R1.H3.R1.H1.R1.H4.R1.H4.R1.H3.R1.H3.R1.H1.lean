import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34937 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208167) (lf 13493731358776) (lf 3589)) (node (lf 46485129) (lf 27688737816) (lf 46485129) (lf 46485129)) (node (lf 8177095005538440) (lf 15971283161130) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29153899) (lf 12663458394126) (lf 29153899) (lf 29153899))) (node (node (lf 9293625257364484) (lf 220075) (lf 17623922301032) (lf 9293625257364484)) (node (lf 13080367549582) (lf 30112530486) (lf 13080367549582) (lf 13080367549582)) (node (lf 16522794081480) (lf 31999238254) (lf 16522794081480) (lf 16522794081480)) (node (lf 34557255405) (lf 12117486886954) (lf 34557255405) (lf 34557255405))) (node (node (lf 76309) (lf 16518886776856) (lf 76309) (lf 76309)) (node (lf 8739122713) (lf 8740318608402496) (lf 8739122713) (lf 8739122713)) (node (lf 47691) (lf 13487288907784) (lf 47691) (lf 47691)) (node (lf 16271600233) (lf 17615046071332) (lf 16271600233) (lf 16271600233))) (node (node (lf 42284693) (lf 16522781974624) (lf 42284693) (lf 42284693)) (node (lf 9020487663444128) (lf 14526155098132) (lf 9020487663444128) (lf 9020487663444128)) (node (lf 117349) (lf 17615039779852) (lf 117349) (lf 117349)) (node (lf 67498689) (lf 13079533877290) (lf 67498689) (lf 67498689)))) (node (node (node (lf 83595) (lf 214327) (lf 27967126588) (lf 83595)) (node (lf 15967660887176) (lf 7262019845134360) (lf 15967660887176) (lf 15967660887176)) (node (lf 11687544079550476) (lf 15971284734000) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 15195228749) (lf 21513664532) (lf 15195228749) (lf 15195228749))) (node (node (lf 53287563) (lf 203119) (lf 53287563) (lf 53287563)) (node (lf 91699) (lf 8740317266225206) (lf 91699) (lf 91699)) (node (lf 16796599297172) (lf 6694669693491208) (lf 16796599297172) (lf 16796599297172)) (node (lf 32407659185) (lf 15966582919216) (lf 32407659185) (lf 32407659185))) (node (node (lf 55913093) (lf 15419383005238) (lf 55913093) (lf 55913093)) (node (lf 99001) (lf 14524541333512) (lf 99001) (lf 99001)) (node (lf 104091) (lf 34414333960) (lf 104091) (lf 104091)) (node (lf 9024343486083256) (lf 6909215659555876) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 25677872791) (lf 14039999593488) (lf 25677872791) (lf 25677872791)) (node (lf 5840188786643076100) (lf 55419040) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62245573) (lf 8316175015505932) (lf 62245573) (lf 62245573)) (node (lf 206083) (lf 16245758416938) (lf 206083) (lf 206083)))) (node (node (node (lf 43324037) (lf 204101) (lf 16386402865212) (lf 43324037)) (node (lf 12864013) (lf 8738252460682270) (lf 12864013) (lf 12864013)) (node (lf 16245767640204) (lf 28374560824) (lf 16245767640204) (lf 16245767640204)) (node (lf 17074804303) (lf 14317312303124) (lf 17074804303) (lf 17074804303))) (node (node (lf 4165213707) (lf 213369) (lf 4165213707) (lf 4165213707)) (node (lf 64320149) (lf 27701320776) (lf 64320149) (lf 64320149)) (node (lf 108231) (lf 13490527963144) (lf 108231) (lf 108231)) (node (lf 16271067733) (lf 54607932) (lf 16271067733) (lf 16271067733))) (node (node (lf 48049799) (lf 58769443) (lf 48049799) (lf 48049799)) (node (lf 25954184863) (lf 14522126453772) (lf 25954184863) (lf 25954184863)) (node (lf 24202299619416) (lf 11703822603276) (lf 24202299619416) (lf 24202299619416)) (node (lf 34425399532) (lf 14316511712294) (lf 34425399532) (lf 34425399532))) (node (node (lf 18979) (lf 58769424) (lf 18979) (lf 18979)) (node (lf 5876288089845695494) (lf 29973575716) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62770887) (lf 8316999649232908) (lf 62770887) (lf 62770887)) (node (lf 206095) (lf 17616928272432) (lf 206095) (lf 206095)))) (node (node (node (lf 39654023) (lf 215375) (lf 8319480261300286) (lf 39654023)) (node (lf 62743211) (lf 8738939655454750) (lf 62743211) (lf 62743211)) (node (lf 8389164252632206) (lf 32804497468) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288291535) (lf 12116681580580) (lf 34288291535) (lf 34288291535))) (node (node (lf 2285640201) (lf 17936) (lf 2285640201) (lf 2285640201)) (node (lf 5588619149531696150) (lf 30120394836) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 31769177) (lf 6204150064894984) (lf 31769177) (lf 31769177)) (node (lf 31780455) (lf 67215520) (lf 31780455) (lf 31780455))) (node (node (lf 29167530633) (lf 14044996081728) (lf 29167530633) (lf 29167530633)) (node (lf 21998972991536) (lf 16795909023756) (lf 21998972991536) (lf 21998972991536)) (node (lf 6381115388755739682) (lf 5992769489751052) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 9024756340350174) (lf 6486041923969066) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 10351222038742022) (lf 6766277536267288) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 11546531175368712) (lf 16246160021542) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 12674635349149768) (lf 27959303182) (lf 12674635349149768) (lf 12674635349149768)) (node (lf 220441) (lf 15970882080816) (lf 220441) (lf 220441))))) (node (node (node (node (lf 34323) (lf 204075) (lf 16379960391736) (lf 34323)) (node (lf 46484105) (lf 33325903896) (lf 46484105) (lf 46484105)) (node (lf 104011) (lf 34415137834) (lf 104011) (lf 104011)) (node (lf 65919723) (lf 15962004813838) (lf 65919723) (lf 65919723))) (node (node (lf 40178309) (lf 202083) (lf 40178309) (lf 40178309)) (node (lf 16380783053966) (lf 7190830493237302) (lf 16380783053966) (lf 16380783053966)) (node (lf 108227) (lf 16798746208360) (lf 108227) (lf 108227)) (node (lf 32409244337) (lf 13491876431914) (lf 32409244337) (lf 32409244337))) (node (node (lf 18977855382532) (lf 13765814292510) (lf 18977855382532) (lf 18977855382532)) (node (lf 21449081646104) (lf 8740319682144328) (lf 21449081646104) (lf 21449081646104)) (node (lf 63059) (lf 16373517940744) (lf 63059) (lf 63059)) (node (lf 13237654830239832) (lf 17615851380772) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 21515282572) (lf 17487010528368) (lf 21515282572) (lf 21515282572)) (node (lf 36419) (lf 34415126548) (lf 36419) (lf 36419)) (node (lf 27576869) (lf 6697144131543052) (lf 27576869) (lf 27576869)) (node (lf 34559353569) (lf 16240641865770) (lf 34559353569) (lf 34559353569)))) (node (node (node (lf 68101) (lf 205113) (lf 34409577532) (lf 68101)) (node (lf 31451858058) (lf 8739900922829848) (lf 31451858058) (lf 31451858058)) (node (lf 28105348805) (lf 34415140912) (lf 28105348805) (lf 28105348805)) (node (lf 63298283) (lf 8385170444404756) (lf 63298283) (lf 63298283))) (node (node (lf 53302923) (lf 211313) (lf 53302923) (lf 53302923)) (node (lf 21043474088978) (lf 8952248134058038) (lf 21043474088978) (lf 21043474088978)) (node (lf 61017) (lf 17611012184072) (lf 61017) (lf 61017)) (node (lf 9023792653377712) (lf 34405957680) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 14430743) (lf 52512328) (lf 14430743) (lf 14430743)) (node (lf 127673) (lf 27952981512) (lf 127673) (lf 127673)) (node (lf 25475661) (lf 5780013988191244) (lf 25475661) (lf 25475661)) (node (lf 128635) (lf 14320000862244) (lf 128635) (lf 128635))) (node (node (lf 7824008820894862) (lf 47737872) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 27567426181) (lf 31717382239) (lf 27567426181) (lf 27567426181)) (node (lf 60132005) (lf 27954018316) (lf 60132005) (lf 60132005)) (node (lf 215971) (lf 17623369175082) (lf 215971) (lf 215971)))) (node (node (node (lf 51714693) (lf 201031) (lf 16799258171452) (lf 51714693)) (node (lf 28598797) (lf 27421874206) (lf 28598797) (lf 28598797)) (node (lf 14918915599) (lf 34415145016) (lf 14918915599) (lf 14918915599)) (node (lf 12886153764588622) (lf 14318386049044) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 10611334667) (lf 219513) (lf 10611334667) (lf 10611334667)) (node (lf 32797451412) (lf 33338486856) (lf 32797451412) (lf 32797451412)) (node (lf 126687) (lf 34401751048) (lf 126687) (lf 126687)) (node (lf 65399539) (lf 32791128124) (lf 65399539) (lf 65399539))) (node (node (lf 7656975881) (lf 62971939) (lf 7656975881) (lf 7656975881)) (node (lf 50163359) (lf 15348102357004) (lf 50163359) (lf 50163359)) (node (lf 34553049809) (lf 13078212148236) (lf 34553049809) (lf 34553049809)) (node (lf 67234028) (lf 12254362756134) (lf 67234028) (lf 67234028))) (node (node (lf 84643) (lf 14044563013648) (lf 84643) (lf 84643)) (node (lf 60661447) (lf 29985163300) (lf 60661447) (lf 60661447)) (node (lf 8671741968485542) (lf 34414336012) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 216337) (lf 15966568216624) (lf 216337) (lf 216337)))) (node (node (node (lf 43851399) (lf 212309) (lf 17623911290942) (lf 43851399)) (node (lf 50160271) (lf 8739764289181726) (lf 50160271) (lf 50160271)) (node (lf 30253883085) (lf 15972899016766) (lf 30253883085) (lf 30253883085)) (node (lf 8953355324476622) (lf 27960360996) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 18693983049736) (lf 26222821392) (lf 18693983049736) (lf 18693983049736)) (node (lf 25683650215) (lf 32271032416) (lf 25683650215) (lf 25683650215)) (node (lf 31765017) (lf 8315212405953544) (lf 31765017) (lf 31765017)) (node (lf 31247927) (lf 16386952846444) (lf 31247927) (lf 31247927))) (node (node (lf 7612490269928596) (lf 14594751899712) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 34544647865) (lf 14521858541582) (lf 34544647865) (lf 34544647865)) (node (lf 117443) (lf 6696456936770572) (lf 117443) (lf 117443)) (node (lf 8989227831901374) (lf 14317318070314) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 118439) (lf 7892177451498520) (lf 118439) (lf 118439)) (node (lf 31327621831) (lf 14523476500522) (lf 31327621831) (lf 31327621831)) (node (lf 33481412297) (lf 5992632319232014) (lf 33481412297) (lf 33481412297)) (node (lf 218399) (lf 8319478382252080) (lf 218399) (lf 218399))))) (node (node (node (node (lf 75397) (lf 198961) (lf 16245762086968) (lf 75397)) (node (lf 61164169) (lf 8457463871340568) (lf 61164169) (lf 61164169)) (node (lf 61709003) (lf 15349185540144) (lf 61709003) (lf 61709003)) (node (lf 62772939) (lf 14319995095054) (lf 62772939) (lf 62772939))) (node (node (lf 13764332424324) (lf 201065) (lf 13764332424324) (lf 13764332424324)) (node (lf 29655601) (lf 8739492632498230) (lf 29655601) (lf 29655601)) (node (lf 12504566293) (lf 34421712492) (lf 12504566293) (lf 12504566293)) (node (lf 34557254377) (lf 16790411339818) (lf 34557254377) (lf 34557254377))) (node (node (lf 55913107) (lf 47737891) (lf 55913107) (lf 55913107)) (node (lf 94903) (lf 8741145121177678) (lf 94903) (lf 94903)) (node (lf 63003) (lf 8316586795498504) (lf 63003) (lf 63003)) (node (lf 13237654558650424) (lf 13078728570916) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 42018956) (lf 13764315328528) (lf 42018956) (lf 42018956)) (node (lf 100933) (lf 29975199786) (lf 100933) (lf 100933)) (node (lf 30722629) (lf 8315625259687948) (lf 30722629) (lf 30722629)) (node (lf 9059871722946752) (lf 6909216464862250) (lf 9059871722946752) (lf 9059871722946752)))) (node (node (node (lf 18092549) (lf 215361) (lf 16381571008572) (lf 18092549)) (node (lf 28598827) (lf 8741137873420312) (lf 28598827) (lf 28598827)) (node (lf 27567950477) (lf 15971285258290) (lf 27567950477) (lf 27567950477)) (node (lf 32408718029) (lf 17614505004052) (lf 32408718029) (lf 32408718029))) (node (node (lf 10339228171) (lf 221553) (lf 10339228171) (lf 10339228171)) (node (lf 16654588003474) (lf 27430787136) (lf 16654588003474) (lf 16654588003474)) (node (lf 36375) (lf 14312745737224) (lf 36375) (lf 36375)) (node (lf 30729779) (lf 24738035768) (lf 30729779) (lf 30729779))) (node (node (lf 40185491) (lf 53516355) (lf 40185491) (lf 40185491)) (node (lf 33470902937) (lf 15971274248200) (lf 33470902937) (lf 33470902937)) (node (lf 65119) (lf 14312746785804) (lf 65119) (lf 65119)) (node (lf 128755) (lf 34414348324) (lf 128755) (lf 128755))) (node (node (lf 59064991) (lf 15417615608848) (lf 59064991) (lf 59064991)) (node (lf 28642216581) (lf 14522669618212) (lf 28642216581) (lf 28642216581)) (node (lf 27577895) (lf 16786373244940) (lf 27577895) (lf 27577895)) (node (lf 201993) (lf 12255704933424) (lf 201993) (lf 201993)))) (node (node (node (lf 69127) (lf 216393) (lf 34423760956) (lf 69127)) (node (lf 28604941) (lf 33327476766) (lf 28604941) (lf 28604941)) (node (lf 11759152057322510) (lf 28371355708) (lf 11759152057322510) (lf 11759152057322510)) (node (lf 32409243343) (lf 15962810120212) (lf 32409243343) (lf 32409243343))) (node (node (lf 41754251) (lf 213919) (lf 41754251) (lf 41754251)) (node (lf 8470687283) (lf 32265789516) (lf 8470687283) (lf 8470687283)) (node (lf 126615) (lf 6696318960945160) (lf 126615) (lf 126615)) (node (lf 127733) (lf 16243339876414) (lf 127733) (lf 127733))) (node (node (lf 9857679021583380) (lf 65073187) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 17480567057566) (lf 29967284236) (lf 17480567057566) (lf 17480567057566)) (node (lf 17622443339984) (lf 11288800413708) (lf 17622443339984) (lf 17622443339984)) (node (lf 13449173914926142) (lf 27960834086) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 84517) (lf 16519547359248) (lf 84517) (lf 84517)) (node (lf 102985) (lf 34415134756) (lf 102985) (lf 102985)) (node (lf 16270021221) (lf 17623898183692) (lf 16270021221) (lf 16270021221)) (node (lf 199957) (lf 34405906480) (lf 199957) (lf 199957)))) (node (node (node (lf 6977933276680327) (lf 214359) (lf 34414364740) (lf 6977933276680327)) (node (lf 44912271) (lf 8459663699918878) (lf 44912271) (lf 44912271)) (node (lf 32405562063) (lf 28374566980) (lf 32405562063) (lf 32405562063)) (node (lf 15195755057) (lf 34402811940) (lf 15195755057) (lf 15195755057))) (node (node (lf 75283) (lf 39863832) (lf 75283) (lf 75283)) (node (lf 33201942183) (lf 34154282096) (lf 33201942183) (lf 33201942183)) (node (lf 56994457) (lf 14317309157384) (lf 56994457) (lf 56994457)) (node (lf 65400503) (lf 6204153822991396) (lf 65400503) (lf 65400503))) (node (node (lf 79387) (lf 16518897262656) (lf 79387) (lf 79387)) (node (lf 25952608929) (lf 16246153730062) (lf 25952608929) (lf 25952608929)) (node (lf 118467) (lf 11701117277196) (lf 118467) (lf 118467)) (node (lf 67501761) (lf 17615852953642) (lf 67501761) (lf 67501761))) (node (node (lf 48057991) (lf 7190139271932952) (lf 48057991) (lf 48057991)) (node (lf 28104297097) (lf 15349183967274) (lf 28104297097) (lf 28104297097)) (node (lf 65393381) (lf 17614234994702) (lf 65393381) (lf 65393381)) (node (lf 204069) (lf 17624981366832) (lf 204069) (lf 204069))))) (node (node (node (node (lf 75399) (lf 202035) (lf 17623909718072) (lf 75399)) (node (lf 12668049639560) (lf 7261744967225368) (lf 12668049639560) (lf 12668049639560)) (node (lf 8247326714725514) (lf 15349990849584) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8812479994762410) (lf 17623361835022) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 11279883) (lf 200045) (lf 11279883) (lf 11279883)) (node (lf 98993) (lf 7473267544726582) (lf 98993) (lf 98993)) (node (lf 6128983214411523092) (lf 11013942417416) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34557254321) (lf 23664293936) (lf 34557254321) (lf 34557254321))) (node (node (lf 40184453) (lf 13768365740086) (lf 40184453) (lf 40184453)) (node (lf 33470902967) (lf 8953351672225876) (lf 33470902967) (lf 33470902967)) (node (lf 108235) (lf 15970871595016) (lf 108235) (lf 108235)) (node (lf 34559355609) (lf 16239836559396) (lf 34559355609) (lf 34559355609))) (node (node (lf 10069198377858062) (lf 12528165338128) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 13578310213) (lf 29978869816) (lf 13578310213) (lf 13578310213)) (node (lf 64344805) (lf 14317578642444) (lf 64344805) (lf 64344805)) (node (lf 201607) (lf 14320002435114) (lf 201607) (lf 201607)))) (node (node (node (lf 18098693) (lf 222127) (lf 31729965116) (lf 18098693)) (node (lf 16012813) (lf 6767927609027614) (lf 16012813) (lf 16012813)) (node (lf 31864494733) (lf 28368205880) (lf 31864494733) (lf 31864494733)) (node (lf 122479) (lf 8315214016566292) (lf 122479) (lf 122479))) (node (node (lf 53811851) (lf 205173) (lf 53811851) (lf 53811851)) (node (lf 64317093) (lf 32262643776) (lf 64317093) (lf 64317093)) (node (lf 114393) (lf 11703821554696) (lf 114393) (lf 114393)) (node (lf 65922739) (lf 16242534570040) (lf 65922739) (lf 65922739))) (node (node (lf 41758355) (lf 54101582) (lf 41758355) (lf 41758355)) (node (lf 17062723127) (lf 14518905216012) (lf 17062723127) (lf 17062723127)) (node (lf 130783) (lf 6202638773266444) (lf 130783) (lf 130783)) (node (lf 67499765) (lf 8601226628356132) (lf 67499765) (lf 67499765))) (node (node (lf 59064985) (lf 52465680) (lf 59064985) (lf 59064985)) (node (lf 8036632260609156) (lf 15349182394404) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64869095) (lf 8316587332369420) (lf 64869095) (lf 64869095)) (node (lf 199949) (lf 6908804953305136) (lf 199949) (lf 199949)))) (node (node (node (lf 10231303) (lf 216397) (lf 15970885750846) (lf 10231303)) (node (lf 10562741395802124) (lf 7261196016713758) (lf 10562741395802124) (lf 10562741395802124)) (node (lf 32132931215) (lf 31197024316) (lf 32132931215) (lf 32132931215)) (node (lf 63299279) (lf 16245752649748) (lf 63299279) (lf 63299279))) (node (node (lf 27824823943) (lf 217471) (lf 27824823943) (lf 27824823943)) (node (lf 7664848407) (lf 30118821966) (lf 7664848407) (lf 7664848407)) (node (lf 23374409) (lf 17614233421832) (lf 23374409) (lf 23374409)) (node (lf 125653) (lf 16244145182788) (lf 125653) (lf 125653))) (node (node (lf 21649239701) (lf 66649123) (lf 21649239701) (lf 21649239701)) (node (lf 8740696625) (lf 28374538252) (lf 8740696625) (lf 8740696625)) (node (lf 52837) (lf 8174063136557068) (lf 52837) (lf 52837)) (node (lf 34560931567) (lf 16789862905894) (lf 34560931567) (lf 34560931567))) (node (node (lf 85543) (lf 17072526508048) (lf 85543) (lf 85543)) (node (lf 14116229701) (lf 28363487270) (lf 14116229701) (lf 14116229701)) (node (lf 12674635349150820) (lf 12116139991054) (lf 12674635349150820) (lf 12674635349150820)) (node (lf 211225) (lf 14320004007984) (lf 211225) (lf 211225)))) (node (node (node (lf 9804452357) (lf 213345) (lf 16248989603944) (lf 9804452357)) (node (lf 62740111) (lf 26891292726) (lf 62740111) (lf 62740111)) (node (lf 32405562057) (lf 34415151172) (lf 32405562057) (lf 32405562057)) (node (lf 25303962933296) (lf 13079022697510) (lf 25303962933296) (lf 25303962933296))) (node (node (lf 40708755) (lf 13765812719640) (lf 40708755) (lf 40708755)) (node (lf 8668024526163094) (lf 8458431312731200) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 65385161) (lf 14317577593864) (lf 65385161) (lf 65385161)) (node (lf 66973367) (lf 14316511188004) (lf 66973367) (lf 66973367))) (node (node (lf 79507) (lf 15420057501768) (lf 79507) (lf 79507)) (node (lf 13288408703136) (lf 14522665423892) (lf 13288408703136) (lf 13288408703136)) (node (lf 120483) (lf 8174475453420556) (lf 120483) (lf 120483)) (node (lf 34560926433) (lf 14318391816234) (lf 34560926433) (lf 34560926433))) (node (node (lf 48582309) (lf 8949357889481752) (lf 48582309) (lf 48582309)) (node (lf 29180138121) (lf 15349989276714) (lf 29180138121) (lf 29180138121)) (node (lf 63296201) (lf 8315213211259918) (lf 63296201) (lf 63296201)) (node (lf 200999) (lf 16241715607602) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 5639) (lf 197931) (lf 27965552696) (lf 5639)) (node (lf 61170343) (lf 28494047256) (lf 61170343) (lf 61170343)) (node (lf 8177644761352328) (lf 16246161070122) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28628523) (lf 13075775780878) (lf 28628523) (lf 28628523))) (node (node (lf 40178311) (lf 221537) (lf 17624190737512) (lf 40178311)) (node (lf 16380783056038) (lf 32260022326) (lf 16380783056038) (lf 16380783056038)) (node (lf 16522794080456) (lf 32804544628) (lf 16522794080456) (lf 16522794080456)) (node (lf 32409246417) (lf 12254925841450) (lf 32409246417) (lf 32409246417))) (node (node (lf 11415071251) (lf 51199006) (lf 11415071251) (lf 11415071251)) (node (lf 16257413687) (lf 8742242753765440) (lf 16257413687) (lf 16257413687)) (node (lf 63069) (lf 27952969736) (lf 63069) (lf 63069)) (node (lf 16271600185) (lf 12116655366180) (lf 16271600185) (lf 16271600185))) (node (node (lf 42284685) (lf 16522790363232) (lf 42284685) (lf 42284685)) (node (lf 17618138390688) (lf 28374542356) (lf 17618138390688) (lf 17618138390688)) (node (lf 28627557) (lf 6274931663331340) (lf 28627557) (lf 28627557)) (node (lf 67494625) (lf 13491852310570) (lf 67494625) (lf 67494625)))) (node (node (node (lf 99979) (lf 219447) (lf 15968447265852) (lf 99979)) (node (lf 15967660886152) (lf 8950869717981208) (lf 15967660886152) (lf 15967660886152)) (node (lf 11688643591178252) (lf 16246162642992) (lf 11688643591178252) (lf 11688643591178252)) (node (lf 29678181) (lf 16239310198804) (lf 29678181) (lf 29678181))) (node (node (lf 40705675) (lf 205711) (lf 40705675) (lf 40705675)) (node (lf 21035421025298) (lf 8951423500331062) (lf 21035421025298) (lf 21035421025298)) (node (lf 8599858840176788) (lf 6905775927597064) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34557239985) (lf 16241460828208) (lf 34557239985) (lf 34557239985))) (node (node (lf 77335) (lf 50415168) (lf 77335) (lf 77335)) (node (lf 50688665) (lf 28355622920) (lf 50688665) (lf 50688665)) (node (lf 128667) (lf 17623897135112) (lf 128667) (lf 128667)) (node (lf 8777846451450040) (lf 8175853064191012) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 7821947101064334) (lf 15414394371088) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 5840189336398889988) (lf 58564768) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62245541) (lf 17616918835212) (lf 62245541) (lf 62245541)) (node (lf 207763) (lf 16795514234922) (lf 207763) (lf 207763)))) (node (node (node (lf 51712645) (lf 206149) (lf 16798721298492) (lf 51712645)) (node (lf 28598821) (lf 8949358694788126) (lf 28598821) (lf 28598821)) (node (lf 16245364197516) (lf 15971286831160) (lf 16245364197516) (lf 16245364197516)) (node (lf 17074802255) (lf 8315626333429780) (lf 17074802255) (lf 17074802255))) (node (node (lf 10607664651) (lf 214393) (lf 10607664651) (lf 10607664651)) (node (lf 64309909) (lf 28506630216) (lf 64309909) (lf 64309909)) (node (lf 126675) (lf 27959300104) (lf 126675) (lf 126675)) (node (lf 25579782202468) (lf 31180509244) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 6414433838244998) (lf 58803808) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 34276212407) (lf 14522663326732) (lf 34276212407) (lf 34276212407)) (node (lf 24202299619416) (lf 12116139466764) (lf 24202299619416) (lf 24202299619416)) (node (lf 67237108) (lf 17615046595622) (lf 67237108) (lf 67237108))) (node (node (lf 20003) (lf 62971920) (lf 20003) (lf 20003)) (node (lf 54366919) (lf 14525353983012) (lf 54366919) (lf 54366919)) (node (lf 62770855) (lf 17618529454092) (lf 62770855) (lf 62770855)) (node (lf 211217) (lf 13080339183664) (lf 211217) (lf 211217)))) (node (node (node (lf 43848327) (lf 216399) (lf 8389849006002238) (lf 43848327)) (node (lf 50160295) (lf 8950045889560606) (lf 50160295) (lf 50160295)) (node (lf 8389164252630158) (lf 67216956) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 66969319) (lf 12666437398564) (lf 66969319) (lf 66969319))) (node (node (lf 6581132813) (lf 83472) (lf 6581132813) (lf 6581132813)) (node (lf 5588619561984085014) (lf 32267886676) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 25473561) (lf 11700580406280) (lf 25473561) (lf 25473561)) (node (lf 31780407) (lf 16248977021032) (lf 31780407) (lf 31780407))) (node (node (lf 29173826201) (lf 14182024780864) (lf 29173826201) (lf 29173826201)) (node (lf 21998972989488) (lf 34415122444) (lf 21998972989488) (lf 21998972989488)) (node (lf 118501) (lf 6203875723856908) (lf 118501) (lf 118501)) (node (lf 9024756340341950) (lf 12117460672554) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 10351222038742022) (lf 7047752515075096) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 11547632701049864) (lf 16383598976038) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 33483510503) (lf 15964430716942) (lf 33483510503) (lf 33483510503)) (node (lf 210207) (lf 16245759989808) (lf 210207) (lf 210207))))) (node (node (node (node (lf 4650039322884967428) (lf 212269) (lf 34408003640) (lf 4650039322884967428)) (node (lf 61170341) (lf 34131213336) (lf 61170341) (lf 61170341)) (node (lf 20748875) (lf 34418283562) (lf 20748875) (lf 20748875)) (node (lf 62248651) (lf 16236883769358) (lf 62248651) (lf 62248651))) (node (node (lf 27017941637) (lf 207203) (lf 27017941637) (lf 27017941637)) (node (lf 16380781481102) (lf 7261199237939254) (lf 16380781481102) (lf 16380781481102)) (node (lf 124627) (lf 34420663912) (lf 124627) (lf 124627)) (node (lf 34557255377) (lf 27961933866) (lf 34557255377) (lf 34557255377))) (node (node (lf 18977856170500) (lf 15419376713758) (lf 18977856170500) (lf 18977856170500)) (node (lf 21456599675446) (lf 8953350061613128) (lf 21456599675446) (lf 21456599675446)) (node (lf 42523) (lf 16785836374024) (lf 42523) (lf 42523)) (node (lf 13237654830239800) (lf 12666411184164) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 42022036) (lf 10878086295568) (lf 42022036) (lf 42022036)) (node (lf 101059) (lf 28363014180) (lf 101059) (lf 101059)) (node (lf 30726757) (lf 6908250365648908) (lf 30726757) (lf 30726757)) (node (lf 34559353537) (lf 16378081343530) (lf 34559353537) (lf 34559353537)))) (node (node (node (lf 3412485) (lf 209815) (lf 27968702524) (lf 3412485)) (node (lf 12867109) (lf 7895888303269912) (lf 12867109) (lf 12867109)) (node (lf 31864494795) (lf 34418286640) (lf 31864494795) (lf 31864494795)) (node (lf 32408721101) (lf 11427313110036) (lf 32408721101) (lf 32408721101))) (node (node (lf 7118946179815563) (lf 216433) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 48064147) (lf 8953347645694006) (lf 48064147) (lf 48064147)) (node (lf 45591) (lf 11014210853896) (lf 45591) (lf 45591)) (node (lf 9023792384942256) (lf 23932729394) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 8138259) (lf 52465731) (lf 8138259) (lf 8138259)) (node (lf 65368729) (lf 28374536200) (lf 65368729) (lf 65368729)) (node (lf 24422989) (lf 5991120222297100) (lf 24422989) (lf 24422989)) (node (lf 33355379) (lf 17618535745572) (lf 33355379) (lf 33355379))) (node (node (lf 7824008685366414) (lf 13218583964688) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 30791799493) (lf 31733923948) (lf 30791799493) (lf 30791799493)) (node (lf 8601235784829092) (lf 15961736378380) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 222127) (lf 8390121199556650) (lf 222127) (lf 222127)))) (node (node (node (lf 43330181) (lf 209223) (lf 34421659708) (lf 43330181)) (node (lf 16009741) (lf 28495620126) (lf 16009741) (lf 16009741)) (node (lf 11759152057324614) (lf 34418290744) (lf 11759152057324614) (lf 11759152057324614)) (node (lf 34288819947) (lf 17616920932372) (lf 34288819947) (lf 34288819947))) (node (node (lf 9501844199707654) (lf 221561) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 32795871380) (lf 34143796296) (lf 32795871380) (lf 32795871380)) (node (lf 114327) (lf 5992631513925640) (lf 114327) (lf 114327)) (node (lf 125683) (lf 67190844) (lf 125683) (lf 125683))) (node (node (lf 7656974857) (lf 62998128) (lf 7656974857) (lf 7656974857)) (node (lf 66944695) (lf 14523737072652) (lf 66944695) (lf 66944695)) (node (lf 30255981217) (lf 16239308101644) (lf 30255981217) (lf 30255981217)) (node (lf 130687) (lf 12666679619622) (lf 130687) (lf 130687))) (node (node (lf 85667) (lf 16518473613328) (lf 85667) (lf 85667)) (node (lf 54365831) (lf 16246159497252) (lf 54365831) (lf 54365831)) (node (lf 119401) (lf 8319473550413836) (lf 119401) (lf 119401)) (node (lf 218385) (lf 16241447172144) (lf 218385) (lf 218385)))) (node (node (node (lf 52240007) (lf 217429) (lf 17624179727422) (lf 52240007)) (node (lf 62750385) (lf 7473264323501086) (lf 62750385) (lf 62750385)) (node (lf 32401366733) (lf 16247776925758) (lf 32401366733) (lf 32401366733)) (node (lf 123505) (lf 15964972306468) (lf 123505) (lf 123505))) (node (node (lf 18698144586764) (lf 32263430160) (lf 18698144586764) (lf 18698144586764)) (node (lf 25683650199) (lf 33344778336) (lf 25683650199) (lf 25683650199)) (node (lf 59093717) (lf 17615038731272) (lf 59093717) (lf 59093717)) (node (lf 65400563) (lf 11429460593700) (lf 65400563) (lf 65400563))) (node (node (lf 7612489329617032) (lf 16518473613347) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 25954181793) (lf 14522663851022) (lf 25954181793) (lf 25954181793)) (node (lf 117411) (lf 17614502906892) (lf 117411) (lf 117411)) (node (lf 67501817) (lf 8174891796815914) (lf 67501817) (lf 67501817))) (node (node (lf 48057991) (lf 8947708622027800) (lf 48057991) (lf 48057991)) (node (lf 28104298121) (lf 15348110221354) (lf 28104298121) (lf 28104298121)) (node (lf 65393383) (lf 11289068849166) (lf 65393383) (lf 65393383)) (node (lf 220447) (lf 17623370747952) (lf 220447) (lf 220447))))) (node (node (node (node (lf 83589) (lf 203057) (lf 16795517904952) (lf 83589)) (node (lf 48587401) (lf 8738938850148376) (lf 48587401) (lf 48587401)) (node (lf 53843595) (lf 28366108720) (lf 53843595) (lf 53843595)) (node (lf 62772907) (lf 17618529978382) (lf 62772907) (lf 62772907))) (node (node (lf 71179) (lf 202089) (lf 71179) (lf 71179)) (node (lf 29647377) (lf 8950598866604086) (lf 29647377) (lf 29647377)) (node (lf 15725791765) (lf 34422242926) (lf 15725791765) (lf 15725791765)) (node (lf 32408720081) (lf 34404384810) (lf 32408720081) (lf 32408720081))) (node (node (lf 40184453) (lf 47793718) (lf 40184453) (lf 40184453)) (node (lf 48590489) (lf 8459670947676244) (lf 48590489) (lf 48590489)) (node (lf 6237280849675981850) (lf 17617723096072) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34559356661) (lf 13491047004196) (lf 34559356661) (lf 34559356661))) (node (node (lf 81439) (lf 14039194284048) (lf 81439) (lf 81439)) (node (lf 11428729413) (lf 28366159920) (lf 11428729413) (lf 11428729413)) (node (lf 30722597) (lf 8597100238495756) (lf 30722597) (lf 30722597)) (node (lf 197891) (lf 8175853869497386) (lf 197891) (lf 197891)))) (node (node (node (lf 9705989) (lf 217409) (lf 16793889441852) (lf 9705989)) (node (lf 16012837) (lf 8952244107526168) (lf 16012837) (lf 16012837)) (node (lf 31863445133) (lf 16246163167282) (lf 31863445133) (lf 31863445133)) (node (lf 63298253) (lf 6204151675507732) (lf 63298253) (lf 63298253))) (node (node (lf 10339228165) (lf 199029) (lf 10339228165) (lf 10339228165)) (node (lf 48588453) (lf 27699223616) (lf 48588453) (lf 48588453)) (node (lf 60951) (lf 17611280620552) (lf 60951) (lf 60951)) (node (lf 65923827) (lf 13081438616632) (lf 65923827) (lf 65923827))) (node (node (lf 41759383) (lf 53577292) (lf 41759383) (lf 41759383)) (node (lf 65368729) (lf 16246152157192) (lf 65368729) (lf 65368729)) (node (lf 48671) (lf 8313288797461516) (lf 48671) (lf 48671)) (node (lf 128747) (lf 8319476771639332) (lf 128747) (lf 128747))) (node (node (lf 25946308249) (lf 17066889341968) (lf 25946308249) (lf 25946308249)) (node (lf 8036632798268098) (lf 15347303339044) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29150759) (lf 34396469260) (lf 29150759) (lf 29150759)) (node (lf 206089) (lf 8315767530480688) (lf 206089) (lf 206089)))) (node (node (node (lf 3936775) (lf 211277) (lf 14320007678014) (lf 3936775)) (node (lf 10559441248733196) (lf 34132786206) (lf 10559441248733196) (lf 10559441248733196)) (node (lf 6020685853350202382) (lf 55418940) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 63299303) (lf 16237689075732) (lf 63299303) (lf 63299303))) (node (node (lf 27824823947) (lf 210303) (lf 27824823947) (lf 27824823947)) (node (lf 7664854567) (lf 33339535436) (lf 7664854567) (lf 7664854567)) (node (lf 8670640303869078) (lf 6907425195051016) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65399525) (lf 16380778830910) (lf 65399525) (lf 65399525))) (node (node (lf 5047131659050690568) (lf 65095288) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 98881) (lf 14525347691532) (lf 98881) (lf 98881)) (node (lf 15491735330976) (lf 6696319497816076) (lf 15491735330976) (lf 15491735330976)) (node (lf 13449173378055230) (lf 15965226039334) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 20079518696452) (lf 17069305270288) (lf 20079518696452) (lf 20079518696452)) (node (lf 14112034373) (lf 34418280484) (lf 14112034373) (lf 14112034373)) (node (lf 16267921993) (lf 17624166620172) (lf 16267921993) (lf 16267921993)) (node (lf 205077) (lf 8175854674803760) (lf 205077) (lf 205077)))) (node (node (node (lf 70153) (lf 215387) (lf 8601230923323460) (lf 70153)) (node (lf 62740135) (lf 8741138678726686) (lf 62740135) (lf 62740135)) (node (lf 30253882057) (lf 15971289976900) (lf 30253882057) (lf 30253882057)) (node (lf 15195230769) (lf 11704633152550) (lf 15195230769) (lf 15195230769))) (node (node (lf 6040083) (lf 42807320) (lf 6040083) (lf 6040083)) (node (lf 6697699689188502) (lf 34156379256) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 59093705) (lf 8315624722817032) (lf 59093705) (lf 59093705)) (node (lf 66973427) (lf 6485628801799204) (lf 66973427) (lf 66973427))) (node (node (lf 8140307) (lf 17068242825280) (lf 8140307) (lf 8140307)) (node (lf 34544644785) (lf 16247764342798) (lf 34544644785) (lf 34544644785)) (node (lf 118435) (lf 6696731814679564) (lf 118435) (lf 118435)) (node (lf 34560930545) (lf 12254899627050) (lf 34560930545) (lf 34560930545))) (node (node (lf 60649127) (lf 7260508016634904) (lf 60649127) (lf 60649127)) (node (lf 29178038921) (lf 28364535850) (lf 29178038921) (lf 29178038921)) (node (lf 61197001) (lf 11426507803662) (lf 61197001) (lf 61197001)) (node (lf 207141) (lf 13492926052402) (lf 207141) (lf 207141))))) (node (node (node (node (lf 83591) (lf 205107) (lf 17624178154552) (lf 83591)) (node (lf 15967660887204) (lf 7472851201331224) (lf 15967660887204) (lf 15967660887204)) (node (lf 105037) (lf 14526162438192) (lf 105037) (lf 105037)) (node (lf 121453) (lf 17624972453902) (lf 121453) (lf 121453))) (node (node (lf 37558923) (lf 203117) (lf 37558923) (lf 37558923)) (node (lf 123569) (lf 8951011183467574) (lf 123569) (lf 123569)) (node (lf 32939281045) (lf 5990982246471688) (lf 32939281045) (lf 32939281045)) (node (lf 32408707761) (lf 13080364874800) (lf 32408707761) (lf 32408707761))) (node (node (lf 76421) (lf 14180660309027) (lf 76421) (lf 76421)) (node (lf 48590489) (lf 14522125405192) (lf 48590489) (lf 48590489)) (node (lf 128723) (lf 16245749504008) (lf 128723) (lf 128723)) (node (lf 34559355577) (lf 16377276037156) (lf 34559355577) (lf 34559355577))) (node (node (lf 10069198377856014) (lf 41434128) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 11427678725) (lf 55394364) (lf 11427678725) (lf 11427678725)) (node (lf 61196997) (lf 17616113525772) (lf 61196997) (lf 61196997)) (node (lf 203659) (lf 8317003675764778) (lf 203659) (lf 203659)))) (node (node (node (lf 18106885) (lf 198981) (lf 31998401596) (lf 18106885)) (node (lf 28604971) (lf 7190140077239326) (lf 28604971) (lf 28604971)) (node (lf 31863442061) (lf 29978818616) (lf 31863442061) (lf 31863442061)) (node (lf 17075330667) (lf 8385582761268244) (lf 17075330667) (lf 17075330667))) (node (node (lf 53811845) (lf 207221) (lf 53811845) (lf 53811845)) (node (lf 64317077) (lf 33336389696) (lf 64317077) (lf 64317077)) (node (lf 111303) (lf 12116138418184) (lf 111303) (lf 111303)) (node (lf 8813030826419378) (lf 16792290388024) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 48049811) (lf 55617571) (lf 48049811) (lf 48049811)) (node (lf 17062723103) (lf 29972568076) (lf 17062723103) (lf 17062723103)) (node (lf 114335) (lf 10189288777740) (lf 114335) (lf 114335)) (node (lf 67499757) (lf 17623904475172) (lf 67499757) (lf 67499757))) (node (node (lf 59081377) (lf 53516304) (lf 59081377) (lf 59081377)) (node (lf 8036632797480068) (lf 22033496100) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61198023) (lf 8386956077071372) (lf 61198023) (lf 61198023)) (node (lf 203021) (lf 14318393389104) (lf 203021) (lf 203021)))) (node (node (node (lf 18619911) (lf 218445) (lf 16383202614334) (lf 18619911)) (node (lf 46487207) (lf 7472302250819614) (lf 46487207) (lf 46487207)) (node (lf 27836386959) (lf 31730751548) (lf 27836386959) (lf 27836386959)) (node (lf 34288293583) (lf 34414340116) (lf 34288293583) (lf 34288293583))) (node (node (lf 54337159) (lf 219519) (lf 54337159) (lf 54337159)) (node (lf 15986880039) (lf 32266313806) (lf 15986880039) (lf 15986880039)) (node (lf 31765077) (lf 11425702497288) (lf 31765077) (lf 31765077)) (node (lf 126583) (lf 34411200580) (lf 126583) (lf 126583))) (node (node (lf 21649238665) (lf 66684542) (lf 21649238665) (lf 21649238665)) (node (lf 8740172337) (lf 15971275296780) (lf 8740172337) (lf 8740172337)) (node (lf 54887) (lf 8314800625960972) (lf 54887) (lf 54887)) (node (lf 34560931519) (lf 34403285030) (lf 34560931519) (lf 34560931519))) (node (node (lf 20210784158726) (lf 17486992433168) (lf 20210784158726) (lf 20210784158726)) (node (lf 11964549641) (lf 29974100006) (lf 11964549641) (lf 11964549641)) (node (lf 12674084653025352) (lf 12665895809038) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 214297) (lf 8176266991667248) (lf 214297) (lf 214297)))) (node (node (node (lf 9804456457) (lf 215393) (lf 34420662376) (lf 9804456457)) (node (lf 50155151) (lf 27428165686) (lf 50155151) (lf 50155151)) (node (lf 15421268400328) (lf 31193931880) (lf 15421268400328) (lf 15421268400328)) (node (lf 25303962931248) (lf 27960885286) (lf 25303962931248) (lf 25303962931248))) (node (node (lf 47000211) (lf 13770107686936) (lf 47000211) (lf 47000211)) (node (lf 8668436978551958) (lf 8739906291539008) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 56988313) (lf 12662653087752) (lf 56988313) (lf 56988313)) (node (lf 64868023) (lf 8174478674646052) (lf 64868023) (lf 64868023))) (node (node (lf 79499) (lf 15420594372684) (lf 79499) (lf 79499)) (node (lf 17618139967664) (lf 14523470733332) (lf 17618139967664) (lf 17618139967664)) (node (lf 124611) (lf 8315212942824460) (lf 124611) (lf 124611)) (node (lf 34560926401) (lf 8316179042037802) (lf 34560926401) (lf 34560926401))) (node (node (lf 43862665) (lf 25809682456) (lf 43862665) (lf 43862665)) (node (lf 31327621769) (lf 14526160865322) (lf 31327621769) (lf 31327621769)) (node (lf 65393353) (lf 12113702576142) (lf 65393353) (lf 65393353)) (node (lf 202023) (lf 34406430770) (lf 202023) (lf 202023)))))) (node (node (node (node (node (lf 9735) (lf 199979) (lf 15967641958456) (lf 9735)) (node (lf 61174439) (lf 30104666136) (lf 61174439) (lf 61174439)) (node (lf 8177645701663880) (lf 16383600024618) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29152811) (lf 13488094214158) (lf 29152811) (lf 29152811))) (node (node (lf 27017941639) (lf 197987) (lf 27017941639) (lf 27017941639)) (node (lf 16378902432910) (lf 33333768246) (lf 16378902432910) (lf 16378902432910)) (node (lf 43603) (lf 67217104) (lf 43603) (lf 43603)) (node (lf 32409246385) (lf 12667242704938) (lf 32409246385) (lf 32409246385))) (node (node (lf 11415071237) (lf 13216058474526) (lf 11415071237) (lf 11415071237)) (node (lf 16255315481) (lf 8953348987871296) (lf 16255315481) (lf 16255315481)) (node (lf 47643) (lf 15961199507464) (lf 47643) (lf 47643)) (node (lf 16271594041) (lf 14317316497444) (lf 16271594041) (lf 16271594041))) (node (node (lf 40708749) (lf 17072546181216) (lf 40708749) (lf 40708749)) (node (lf 99907) (lf 15971277393940) (lf 99907) (lf 99907)) (node (lf 30724709) (lf 6486037897437196) (lf 30724709) (lf 30724709)) (node (lf 67494593) (lf 27961882666) (lf 67494593) (lf 67494593)))) (node (node (node (lf 99987) (lf 198969) (lf 16243326221372) (lf 99987)) (node (lf 87595) (lf 7473263518194712) (lf 87595) (lf 87595)) (node (lf 11688645605233676) (lf 16247773255728) (lf 11688645605233676) (lf 11688645605233676)) (node (lf 29678157) (lf 5992633124538388) (lf 29678157) (lf 29678157))) (node (node (lf 44899979) (lf 207215) (lf 44899979) (lf 44899979)) (node (lf 21043474884130) (lf 8459666921144374) (lf 21043474884130) (lf 21043474884130)) (node (lf 16796195850388) (lf 14312477300744) (lf 16796195850388) (lf 16796195850388)) (node (lf 9023792654438576) (lf 16378899782704) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 8139287) (lf 51216448) (lf 8139287) (lf 8139287)) (node (lf 65372857) (lf 29966235656) (lf 65372857) (lf 65372857)) (node (lf 17209720673434) (lf 17624165571592) (lf 17209720673434) (lf 17209720673434)) (node (lf 9024343482937528) (lf 8316590553594916) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 7824008820896918) (lf 17063668104208) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 5840189336935760900) (lf 31717382227) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64342725) (lf 13075507345420) (lf 64342725) (lf 64342725)) (node (lf 208131) (lf 34414351402) (lf 208131) (lf 208131)))) (node (node (node (lf 39131781) (lf 209221) (lf 34420609084) (lf 39131781)) (node (lf 16015885) (lf 25811255326) (lf 16015885) (lf 16015885)) (node (lf 16245767637132) (lf 16246164740152) (lf 16245767637132) (lf 16245767637132)) (node (lf 12886153900119142) (lf 8597101312237588) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 4165213703) (lf 215971) (lf 4165213703) (lf 4165213703)) (node (lf 24742807700) (lf 30117249096) (lf 24742807700) (lf 24742807700)) (node (lf 108183) (lf 16239307053064) (lf 108183) (lf 108183)) (node (lf 25579378755668) (lf 31717382204) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 78361) (lf 58769475) (lf 78361) (lf 78361)) (node (lf 50691743) (lf 15347297047564) (lf 50691743) (lf 50691743)) (node (lf 47270116444) (lf 12665895284748) (lf 47270116444) (lf 47270116444)) (node (lf 67237100) (lf 12116923801638) (lf 67237100) (lf 67237100))) (node (node (lf 22051) (lf 65073168) (lf 22051) (lf 22051)) (node (lf 60658375) (lf 15349987703844) (lf 60658375) (lf 60658375)) (node (lf 64868007) (lf 15970872643596) (lf 64868007) (lf 64868007)) (node (lf 213265) (lf 13492657616944) (lf 213265) (lf 213265)))) (node (node (node (lf 52236935) (lf 221519) (lf 17623374417982) (lf 52236935)) (node (lf 46485135) (lf 8739489411272734) (lf 46485135) (lf 46485135)) (node (lf 8389164117101710) (lf 67223100) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62770895) (lf 22053681188) (lf 62770895) (lf 62770895))) (node (node (lf 6581132809) (lf 99856) (lf 6581132809) (lf 6581132809)) (node (lf 25684176563) (lf 33341632596) (lf 25684176563) (lf 25684176563)) (node (lf 31765065) (lf 6696731277808648) (lf 31765065) (lf 31765065)) (node (lf 33353331) (lf 16386415975528) (lf 33353331) (lf 33353331))) (node (node (lf 6484940155332744) (lf 14182435036224) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 21998972465200) (lf 34418268172) (lf 21998972465200) (lf 21998972465200)) (node (lf 120549) (lf 6485350702664716) (lf 120549) (lf 120549)) (node (lf 9024756338244798) (lf 6697148158074922) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 93863) (lf 7188490004479000) (lf 93863) (lf 93863)) (node (lf 11547632701048840) (lf 16795915839526) (lf 11547632701048840) (lf 11547632701048840)) (node (lf 32407670473) (lf 16239308625934) (lf 32407670473) (lf 32407670473)) (node (lf 215327) (lf 16795515807792) (lf 215327) (lf 215327))))) (node (node (node (node (lf 69253) (lf 215341) (lf 14320006105144) (lf 69253)) (node (lf 48581257) (lf 7190826466705432) (lf 48581257) (lf 48581257)) (node (lf 20747787) (lf 14523746509872) (lf 20747787) (lf 20747787)) (node (lf 62248619) (lf 16374323247118) (lf 62248619) (lf 62248619))) (node (node (lf 52761221) (lf 209251) (lf 52761221) (lf 52761221)) (node (lf 90673) (lf 7472855227863094) (lf 90673) (lf 90673)) (node (lf 108179) (lf 34420670056) (lf 108179) (lf 108179)) (node (lf 34557255345) (lf 15965777612842) (lf 34557255345) (lf 34557255345))) (node (node (lf 40184467) (lf 17064349200414) (lf 40184467) (lf 40184467)) (node (lf 21456597838872) (lf 8741144852742220) (lf 21456597838872) (lf 21456597838872)) (node (lf 63051) (lf 34395420680) (lf 63051) (lf 63051)) (node (lf 13237654830231608) (lf 8316178236731428) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 42022028) (lf 12527360028688) (lf 42022028) (lf 42022028)) (node (lf 102083) (lf 29973626916) (lf 102083) (lf 102083)) (node (lf 28625477) (lf 14317310205964) (lf 28625477) (lf 28625477)) (node (lf 34559345345) (lf 16790399776810) (lf 34559345345) (lf 34559345345)))) (node (node (node (lf 5509637) (lf 211265) (lf 15969252575292) (lf 5509637)) (node (lf 16015915) (lf 8458838260885528) (lf 16015915) (lf 16015915)) (node (lf 28105348749) (lf 14524552343602) (lf 28105348749) (lf 28105348749)) (node (lf 62248653) (lf 14315970120724) (lf 62248653) (lf 62248653))) (node (node (lf 72205) (lf 218023) (lf 72205) (lf 72205)) (node (lf 63794867) (lf 8953897401511990) (lf 63794867) (lf 63794867)) (node (lf 48663) (lf 5991119685426184) (lf 48663) (lf 48663)) (node (lf 124531) (lf 16241729263666) (lf 124531) (lf 124531))) (node (node (lf 8138247) (lf 52528712) (lf 8138247) (lf 8138247)) (node (lf 50688665) (lf 27952987656) (lf 50688665) (lf 50688665)) (node (lf 49759) (lf 9776971914252) (lf 49759) (lf 49759)) (node (lf 33355371) (lf 15970878935076) (lf 33355371) (lf 33355371))) (node (node (lf 42286745) (lf 14043220831248) (lf 42286745) (lf 42286745)) (node (lf 28641168005) (lf 67223200) (lf 28641168005) (lf 28641168005)) (node (lf 118375) (lf 16236615333900) (lf 118375) (lf 118375)) (node (lf 198921) (lf 8601227433662506) (lf 198921) (lf 198921)))) (node (node (node (lf 51718789) (lf 211273) (lf 16799526607932) (lf 51718789)) (node (lf 28604965) (lf 30106239006) (lf 28604965) (lf 28604965)) (node (lf 11758050531118094) (lf 28369779772) (lf 11758050531118094) (lf 11758050531118094)) (node (lf 63299307) (lf 13488899520532) (lf 63299307) (lf 63299307))) (node (node (lf 9505142734590982) (lf 199555) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 32797444244) (lf 28507678796) (lf 32797444244) (lf 32797444244)) (node (lf 126663) (lf 6203737748031496) (lf 126663) (lf 126663)) (node (lf 65399525) (lf 13494560786494) (lf 65399525) (lf 65399525))) (node (node (lf 9855475836790792) (lf 62971971) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 34275683999) (lf 14524542382092) (lf 34275683999) (lf 34275683999)) (node (lf 34553049761) (lf 5992632050796556) (lf 34553049761) (lf 34553049761)) (node (lf 13449173917031518) (lf 13078997006374) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 87715) (lf 17068231524368) (lf 87715) (lf 87715)) (node (lf 60657287) (lf 16247770109988) (lf 60657287) (lf 60657287)) (node (lf 16270021223) (lf 17623361310732) (lf 16270021223) (lf 16270021223)) (node (lf 220433) (lf 16378886649904) (lf 220433) (lf 220433)))) (node (node (node (lf 43855495) (lf 218453) (lf 15970887323716) (lf 43855495)) (node (lf 62743183) (lf 7895889108576286) (lf 62743183) (lf 62743183)) (node (lf 30253883081) (lf 34415148094) (lf 30253883081) (lf 30253883081)) (node (lf 15195757161) (lf 16239850215460) (lf 15195757161) (lf 15195757161))) (node (node (lf 18698144586760) (lf 12528862129176) (lf 18698144586760) (lf 18698144586760)) (node (lf 33201942195) (lf 34150087776) (lf 33201942195) (lf 33201942195)) (node (lf 56994505) (lf 12112897269768) (lf 56994505) (lf 56994505)) (node (lf 66974455) (lf 8596416264948772) (lf 66974455) (lf 66974455))) (node (node (lf 7612490269928584) (lf 16518487007296) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 34544647857) (lf 28357195790) (lf 34544647857) (lf 34544647857)) (node (lf 120551) (lf 6204150601765900) (lf 120551) (lf 120551)) (node (lf 67501809) (lf 8315629286219818) (lf 67501809) (lf 67501809))) (node (node (lf 60649127) (lf 24467500056) (lf 60649127) (lf 60649127)) (node (lf 29180138181) (lf 14523744937002) (lf 29180138181) (lf 29180138181)) (node (lf 61198025) (lf 6696319766251534) (lf 61198025) (lf 61198025)) (node (lf 198949) (lf 8601228238968880) (lf 198949) (lf 198949))))) (node (node (node (node (lf 99973) (lf 197939) (lf 34414358584) (lf 99973)) (node (lf 61174449) (lf 8950045084254232) (lf 61174449) (lf 61174449)) (node (lf 61710027) (lf 29976721456) (lf 61710027) (lf 61710027)) (node (lf 65918635) (lf 16383190031374) (lf 65918635) (lf 65918635))) (node (node (lf 3938827) (lf 207209) (lf 3938827) (lf 3938827)) (node (lf 15183667729) (lf 8458292531599414) (lf 15183667729) (lf 15183667729)) (node (lf 6128983214411523140) (lf 34423809652) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32408720049) (lf 12255731147824) (lf 32408720049) (lf 32408720049))) (node (node (lf 78485) (lf 47744566) (lf 78485) (lf 78485)) (node (lf 65368759) (lf 8741145926484052) (lf 65368759) (lf 65368759)) (node (lf 128735) (lf 14319993522184) (lf 128735) (lf 128735)) (node (lf 33485089465) (lf 27960309796) (lf 33485089465) (lf 33485089465))) (node (node (lf 10069194215795726) (lf 14176633761808) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 13576213061) (lf 29976772656) (lf 13576213061) (lf 13576213061)) (node (lf 26511909) (lf 17615845089292) (lf 26511909) (lf 26511909)) (node (lf 199555) (lf 8316591358901290) (lf 199555) (lf 199555)))) (node (node (node (lf 18094597) (lf 219457) (lf 34411153468) (lf 18094597)) (node (lf 11291149) (lf 8953893374980120) (lf 11291149) (lf 11291149)) (node (lf 31864494789) (lf 16795918985266) (lf 31864494789) (lf 31864494789)) (node (lf 62245581) (lf 11702191019028) (lf 62245581) (lf 62245581))) (node (node (lf 20193805) (lf 200053) (lf 20193805) (lf 20193805)) (node (lf 64320179) (lf 28504533056) (lf 64320179) (lf 64320179)) (node (lf 6165082517612825622) (lf 10188751906824) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64349875) (lf 13493755480120) (lf 64349875) (lf 64349875))) (node (node (lf 40185479) (lf 54041635) (lf 40185479) (lf 40185479)) (node (lf 97855) (lf 16795907975176) (lf 97855) (lf 97855)) (node (lf 115423) (lf 17611281669132) (lf 115423) (lf 115423)) (node (lf 66975475) (lf 17623367602212) (lf 66975475) (lf 66975475))) (node (node (lf 30241275545) (lf 17479207775248) (lf 30241275545) (lf 30241275545)) (node (lf 7473132551373956) (lf 14523474927652) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27037223) (lf 6909212438330380) (lf 27037223) (lf 27037223)) (node (lf 208137) (lf 17616122962992) (lf 208137) (lf 208137)))) (node (node (node (lf 10228231) (lf 212301) (lf 8317006360119358) (lf 10228231)) (node (lf 10562739783616524) (lf 7050089782607902) (lf 10562739783616524) (lf 10562739783616524)) (node (lf 32132931275) (lf 58564668) (lf 32132931275) (lf 32132931275)) (node (lf 34288819919) (lf 16375128553492) (lf 34288819919) (lf 34288819919))) (node (node (lf 54337163) (lf 211867) (lf 54337163) (lf 54337163)) (node (lf 8470687271) (lf 34144844876) (lf 8470687271) (lf 8470687271)) (node (lf 111193) (lf 14315698538504) (lf 111193) (lf 111193)) (node (lf 64342741) (lf 34409627710) (lf 64342741) (lf 64342741))) (node (node (lf 9857679021583368) (lf 65073219) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8740698681) (lf 15349981412364) (lf 8740698681) (lf 8740698681)) (node (lf 17622443339936) (lf 6907425731921932) (lf 17622443339936) (lf 17622443339936)) (node (lf 6885977045520137278) (lf 16240104994854) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 84613) (lf 15420568410128) (lf 84613) (lf 84613)) (node (lf 9816541705) (lf 14522670142502) (lf 9816541705) (lf 9816541705)) (node (lf 16270021193) (lf 17624971929612) (lf 16270021193) (lf 16270021193)) (node (lf 206101) (lf 8316592164207664) (lf 206101) (lf 206101)))) (node (node (node (lf 3359904263) (lf 207763) (lf 17623912863812) (lf 3359904263)) (node (lf 50157199) (lf 8742238190362654) (lf 50157199) (lf 50157199)) (node (lf 32401365705) (lf 16246167885892) (lf 32401365705) (lf 32401365705)) (node (lf 25303962933352) (lf 12116950016038) (lf 25303962933352) (lf 25303962933352))) (node (node (lf 13380115) (lf 39880216) (lf 13380115) (lf 13380115)) (node (lf 8668436978558118) (lf 7472856570040384) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 65389273) (lf 17615844040712) (lf 65389273) (lf 65389273)) (node (lf 64874167) (lf 11704338502692) (lf 64874167) (lf 64874167))) (node (node (lf 8140299) (lf 17068653080640) (lf 8140299) (lf 8140299)) (node (lf 34544644769) (lf 34418269198) (lf 34544644769) (lf 34544644769)) (node (lf 124651) (lf 6907838048785420) (lf 124651) (lf 124651)) (node (lf 34560930529) (lf 17616121390122) (lf 34560930529) (lf 34560930529))) (node (node (lf 31052353159) (lf 7471614250740760) (lf 31052353159) (lf 31052353159)) (node (lf 31325522569) (lf 29975148586) (lf 31325522569) (lf 31325522569)) (node (lf 33483510473) (lf 11701385712654) (lf 33483510473) (lf 33483510473)) (node (lf 208165) (lf 27963979826) (lf 208165) (lf 208165))))) (node (node (node (node (lf 99975) (lf 210231) (lf 17624983463992) (lf 99975)) (node (lf 15966584522888) (lf 7895063669542936) (lf 15966584522888) (lf 15966584522888)) (node (lf 14649952781) (lf 28374556720) (lf 14649952781) (lf 14649952781)) (node (lf 15195231821) (lf 11703824700436) (lf 15195231821) (lf 15195231821))) (node (node (lf 40704651) (lf 197999) (lf 40704651) (lf 40704651)) (node (lf 63275697) (lf 7895892329801782) (lf 63275697) (lf 63275697)) (node (lf 16796599297220) (lf 6202088480577544) (lf 16796599297220) (lf 16796599297220)) (node (lf 34557252305) (lf 13492681738288) (lf 34557252305) (lf 34557252305))) (node (node (lf 55913093) (lf 14180660315702) (lf 55913093) (lf 55913093)) (node (lf 65368759) (lf 14522662278152) (lf 65368759) (lf 65368759)) (node (lf 108187) (lf 16383188458504) (lf 108187) (lf 108187)) (node (lf 9024343486091480) (lf 16789594470436) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 21650814607) (lf 13215362726928) (lf 21650814607) (lf 21650814607)) (node (lf 13578312261) (lf 58540092) (lf 13578312261) (lf 13578312261)) (node (lf 61196965) (lf 12663189958668) (lf 61196965) (lf 61196965)) (node (lf 204035) (lf 17618537318442) (lf 204035) (lf 204035)))) (node (node (node (lf 37032581) (lf 200005) (lf 67215420) (lf 37032581)) (node (lf 28595725) (lf 7471615056047134) (lf 28595725) (lf 28595725)) (node (lf 16245767640260) (lf 15349992946744) (lf 16245767640260) (lf 16245767640260)) (node (lf 17075330663) (lf 17615041877012) (lf 17075330663) (lf 17075330663))) (node (node (lf 27417449604) (lf 203659) (lf 27417449604) (lf 27417449604)) (node (lf 48581269) (lf 34141699136) (lf 48581269) (lf 48581269)) (node (lf 126681) (lf 21510518792) (lf 126681) (lf 126681)) (node (lf 125557) (lf 25543343164) (lf 125557) (lf 125557))) (node (node (lf 41758343) (lf 55617603) (lf 41758343) (lf 41758343)) (node (lf 17062194719) (lf 14521858017292) (lf 17062194719) (lf 17062194719)) (node (lf 115297) (lf 14313552095244) (lf 115297) (lf 115297)) (node (lf 65923821) (lf 17624978221092) (lf 65923821) (lf 65923821))) (node (node (lf 30249665177) (lf 54041616) (lf 30249665177) (lf 30249665177)) (node (lf 101959) (lf 28362962980) (lf 101959) (lf 101959)) (node (lf 61197991) (lf 17617724144652) (lf 61197991) (lf 61197991)) (node (lf 197903) (lf 8316179847344176) (lf 197903) (lf 197903)))) (node (node (node (lf 18632199) (lf 210255) (lf 16795519477822) (lf 18632199)) (node (lf 50160299) (lf 7894514719031326) (lf 50160299) (lf 50160299)) (node (lf 8389164252632262) (lf 31733897276) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 66969323) (lf 11429486808100) (lf 66969323) (lf 66969323))) (node (node (lf 54345359) (lf 221567) (lf 54345359) (lf 54345359)) (node (lf 8470160935) (lf 33340059726) (lf 8470160935) (lf 8470160935)) (node (lf 23374361) (lf 14315966974984) (lf 23374361) (lf 23374361)) (node (lf 31780467) (lf 31193120872) (lf 31780467) (lf 31780467))) (node (node (lf 24872563349) (lf 13769707917376) (lf 24872563349) (lf 24872563349)) (node (lf 11263474171670576) (lf 16246153205772) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 58983) (lf 8385169370662924) (lf 58983) (lf 58983)) (node (lf 34560925375) (lf 17618536269862) (lf 34560925375) (lf 34560925375))) (node (node (lf 20217230544418) (lf 17488066179088) (lf 20217230544418) (lf 20217230544418)) (node (lf 14112033289) (lf 15349988228134) (lf 14112033289) (lf 14112033289)) (node (lf 12674634408839240) (lf 21512091662) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 217369) (lf 8317004481071152) (lf 217369) (lf 217369)))) (node (node (node (lf 9290325648739332) (lf 217441) (lf 34421710956) (lf 9290325648739332)) (node (lf 62738063) (lf 27696602166) (lf 62738063) (lf 62738063)) (node (lf 16520780028104) (lf 31730802796) (lf 16520780028104) (lf 16520780028104)) (node (lf 25303962406960) (lf 16240118650918) (lf 25303962406960) (lf 25303962406960))) (node (node (lf 47003283) (lf 15415080173592) (lf 47003283) (lf 47003283)) (node (lf 8668436843023510) (lf 7895893671979072) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 65385113) (lf 14318382903304) (lf 65385113) (lf 65385113)) (node (lf 8953906156129462) (lf 8315216164049956) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 41760403) (lf 15421659725908) (lf 41760403) (lf 41760403)) (node (lf 17618139967648) (lf 28358768660) (lf 17618139967648) (lf 17618139967648)) (node (lf 100003) (lf 8385581687526412) (lf 100003) (lf 100003)) (node (lf 67498737) (lf 8386547786739754) (lf 67498737) (lf 67498737))) (node (node (lf 61165221) (lf 26883428376) (lf 61165221) (lf 61165221)) (node (lf 8177645701663940) (lf 28374553642) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8742248285587656) (lf 14317310730254) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 204071) (lf 16245760514098) (lf 204071) (lf 204071)))))) (node (node (node (node (node (lf 9739) (lf 203051) (lf 16242520913976) (lf 9739)) (node (lf 48587429) (lf 32252157976) (lf 48587429) (lf 48587429)) (node (lf 8177645701662856) (lf 16795916888106) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62773995) (lf 27954542606) (lf 62773995) (lf 62773995))) (node (node (lf 52761223) (lf 200035) (lf 52761223) (lf 52761223)) (node (lf 16380783056014) (lf 34139077686) (lf 16380783056014) (lf 16380783056014)) (node (lf 109267) (lf 16248990390376) (lf 109267) (lf 109267)) (node (lf 34557255401) (lf 22858987562) (lf 34557255401) (lf 34557255401))) (node (node (lf 18969802318852) (lf 13426109218846) (lf 18969802318852) (lf 18969802318852)) (node (lf 16257413657) (lf 7895894745720904) (lf 16257413657) (lf 16257413657)) (node (lf 42571) (lf 16236078462984) (lf 42571) (lf 42571)) (node (lf 16271069753) (lf 8315628480913444) (lf 16271069753) (lf 16271069753))) (node (node (lf 42281613) (lf 17074693664880) (lf 42281613) (lf 42281613)) (node (lf 35395) (lf 16246155302932) (lf 35395) (lf 35395)) (node (lf 27576901) (lf 12113434140684) (lf 27576901) (lf 27576901)) (node (lf 67486401) (lf 15965762910250) (lf 67486401) (lf 67486401)))) (node (node (node (lf 6836920372497540) (lf 201017) (lf 16380765699132) (lf 6836920372497540)) (node (lf 20492642436106) (lf 7895475986406424) (lf 20492642436106) (lf 20492642436106)) (node (lf 11688645605230604) (lf 16795918460976) (lf 11688645605230604) (lf 11688645605230604)) (node (lf 12814822679300172) (lf 11289874155540) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 44906123) (lf 209263) (lf 44906123) (lf 44906123)) (node (lf 10774259140674578) (lf 8741141899952182) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 45639) (lf 8313150821636104) (lf 45639) (lf 45639)) (node (lf 8495820645179568) (lf 16791216646192) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 6565383) (lf 52465699) (lf 6565383) (lf 6565383)) (node (lf 94873) (lf 15349980363784) (lf 94873) (lf 94873)) (node (lf 25475669) (lf 11014211902476) (lf 25475669) (lf 25475669)) (node (lf 9024343214502072) (lf 17617730436132) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 7824008820896910) (lf 17475986537488) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 28642218693) (lf 31730778220) (lf 28642218693) (lf 28642218693)) (node (lf 64342693) (lf 13487825778700) (lf 64342693) (lf 64342693)) (node (lf 209815) (lf 8319477576945706) (lf 209815) (lf 209815)))) (node (node (node (lf 43326085) (lf 197959) (lf 16386939738172) (lf 43326085)) (node (lf 28604977) (lf 26885001246) (lf 28604977) (lf 28604977)) (node (lf 106063) (lf 16795920558136) (lf 106063) (lf 106063)) (node (lf 12885191691914318) (lf 17615847186452) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 10611335695) (lf 217465) (lf 10611335695) (lf 10611335695)) (node (lf 32797451428) (lf 32264740936) (lf 32797451428) (lf 32797451428)) (node (lf 114375) (lf 16789062871048) (lf 114375) (lf 114375)) (node (lf 25579782195284) (lf 31985818684) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 7656975893) (lf 58820192) (lf 7656975893) (lf 7656975893)) (node (lf 66945727) (lf 14523468636172) (lf 66945727) (lf 66945727)) (node (lf 47270116440) (lf 21511567372) (lf 47270116440) (lf 47270116440)) (node (lf 65661164) (lf 14317317021734) (lf 65661164) (lf 65661164))) (node (node (lf 26147) (lf 66649104) (lf 26147) (lf 26147)) (node (lf 52792967) (lf 28374550564) (lf 52792967) (lf 52792967)) (node (lf 60657319) (lf 16245750552588) (lf 60657319) (lf 60657319)) (node (lf 215313) (lf 27963455536) (lf 215313) (lf 215313)))) (node (node (node (lf 39657095) (lf 211285) (lf 8390123883911230) (lf 39657095)) (node (lf 62743207) (lf 8458289310373918) (lf 62743207) (lf 62743207)) (node (lf 28105874121) (lf 29985176638) (lf 28105874121) (lf 28105874121)) (node (lf 66969295) (lf 13078754262052) (lf 66969295) (lf 66969295))) (node (node (lf 6581131785) (lf 25812566032) (lf 6581131785) (lf 6581131785)) (node (lf 24878343847) (lf 34146942036) (lf 24878343847) (lf 24878343847)) (node (lf 23368217) (lf 14316503847944) (lf 23368217) (lf 23368217)) (node (lf 33353271) (lf 34420637800) (lf 33353271) (lf 33353271))) (node (node (lf 7610840062175368) (lf 14594341644352) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 25954185889) (lf 29972569102) (lf 25954185889) (lf 25954185889)) (node (lf 124645) (lf 11426239368204) (lf 124645) (lf 124645)) (node (lf 9024755801373886) (lf 6908254392180778) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 85639) (lf 7469964983286808) (lf 85639) (lf 85639)) (node (lf 28104298181) (lf 34415135782) (lf 28104298181) (lf 28104298181)) (node (lf 63296231) (lf 34401754126) (lf 63296231) (lf 63296231)) (node (lf 217375) (lf 34414354480) (lf 217375) (lf 217375))))) (node (node (node (node (lf 71301) (lf 219437) (lf 17618540988472) (lf 71301)) (node (lf 61174437) (lf 7472301445513240) (lf 61174437) (lf 61174437)) (node (lf 54368971) (lf 14524551819312) (lf 54368971) (lf 54368971)) (node (lf 65920747) (lf 34396993550) (lf 65920747) (lf 65920747))) (node (node (lf 52769417) (lf 199017) (lf 52769417) (lf 52769417)) (node (lf 17064465) (lf 7895067696074806) (lf 17064465) (lf 17064465)) (node (lf 109141) (lf 16386966215788) (lf 109141) (lf 109141)) (node (lf 32409232049) (lf 16240655521834) (lf 32409232049) (lf 32409232049))) (node (node (lf 76435) (lf 17068644167710) (lf 76435) (lf 76435)) (node (lf 50688695) (lf 8953350598484044) (lf 50688695) (lf 50688695)) (node (lf 38427) (lf 14319188212744) (lf 38427) (lf 38427)) (node (lf 13237654827085880) (lf 17616925126692) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 40446092) (lf 39858192) (lf 40446092) (lf 40446092)) (node (lf 104131) (lf 28364587050) (lf 104131) (lf 104131)) (node (lf 28625445) (lf 8174887770284044) (lf 28625445) (lf 28625445)) (node (lf 34557248193) (lf 34404333610) (lf 34557248193) (lf 34557248193)))) (node (node (node (lf 9703941) (lf 213313) (lf 16244131530812) (lf 9703941)) (node (lf 12867085) (lf 8740313239693336) (lf 12867085) (lf 12867085)) (node (lf 31863445189) (lf 28366633010) (lf 31863445189) (lf 31863445189)) (node (lf 63298277) (lf 8174201649253396) (lf 63298277) (lf 63298277))) (node (node (lf 4463115) (lf 219505) (lf 4463115) (lf 4463115)) (node (lf 63792787) (lf 26893914176) (lf 63792787) (lf 63792787)) (node (lf 60999) (lf 9776435043336) (lf 60999) (lf 60999)) (node (lf 32303731) (lf 16379168218162) (lf 32303731) (lf 32303731))) (node (node (lf 14433815) (lf 53516323) (lf 14433815) (lf 14433815)) (node (lf 65372857) (lf 29985148936) (lf 65372857) (lf 65372857)) (node (lf 48719) (lf 6694807669316620) (lf 48719) (lf 48719)) (node (lf 130811) (lf 16245756844068) (lf 130811) (lf 130811))) (node (node (lf 50676383) (lf 14592978742288) (lf 50676383) (lf 50676383)) (node (lf 30791801541) (lf 14522132745252) (lf 30791801541) (lf 30791801541)) (node (lf 29151847) (lf 16374054811660) (lf 29151847) (lf 29151847)) (node (lf 200969) (lf 17623906048042) (lf 200969) (lf 200969)))) (node (node (node (lf 51726981) (lf 214345) (lf 34422185020) (lf 51726981)) (node (lf 28592653) (lf 32253730846) (lf 28592653) (lf 28592653)) (node (lf 11759152057324558) (lf 29980392508) (lf 11759152057324558) (lf 11759152057324558)) (node (lf 34288819943) (lf 27956115476) (lf 34288819943) (lf 34288819943))) (node (node (lf 9505144613639174) (lf 201607) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 93751) (lf 30118297676) (lf 93751) (lf 93751)) (node (lf 102039) (lf 11288263542792) (lf 102039) (lf 102039)) (node (lf 65399509) (lf 15968461967422) (lf 65399509) (lf 65399509))) (node (node (lf 9857674860046344) (lf 63014512) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 66944671) (lf 28356671500) (lf 66944671) (lf 66944671)) (node (lf 34553045665) (lf 6203738284902412) (lf 34553045665) (lf 34553045665)) (node (lf 13449173917023294) (lf 13491315439654) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 91811) (lf 14045636759568) (lf 91811) (lf 91811)) (node (lf 8106588688450694) (lf 16383598451748) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16267923017) (lf 8601223407130636) (lf 16267923017) (lf 16267923017)) (node (lf 198933) (lf 16791205083184) (lf 198933) (lf 198933)))) (node (node (node (lf 52252295) (lf 210263) (lf 16245765232708) (lf 52252295)) (node (lf 50157223) (lf 8458839066191902) (lf 50157223) (lf 50157223)) (node (lf 32401366729) (lf 34418293822) (lf 32401366729) (lf 32401366729)) (node (lf 15195757105) (lf 16377289169956) (lf 15195757105) (lf 15195757105))) (node (node (lf 18698144585736) (lf 13424765463576) (lf 18698144585736) (lf 18698144585736)) (node (lf 25683644055) (lf 33348972656) (lf 25683644055) (lf 25683644055)) (node (lf 65385173) (lf 6908249828777992) (lf 65385173) (lf 65385173)) (node (lf 65400551) (lf 17614509198372) (lf 65400551) (lf 65400551))) (node (node (lf 7612490269927560) (lf 16518473614912) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 34544647841) (lf 29967808526) (lf 34544647841) (lf 34544647841)) (node (lf 124647) (lf 6485625580573708) (lf 124647) (lf 124647)) (node (lf 67501793) (lf 8597104265027626) (lf 67501793) (lf 67501793))) (node (node (lf 60640903) (lf 7049401782529048) (lf 60640903) (lf 60640903)) (node (lf 31327621829) (lf 14524550246442) (lf 31327621829) (lf 31327621829)) (node (lf 33483510501) (lf 8314800894396430) (lf 33483510501) (lf 33483510501)) (node (lf 199973) (lf 17623907620912) (lf 199973) (lf 199973))))) (node (node (node (node (lf 71303) (lf 199987) (lf 17623372845112) (lf 71303)) (node (lf 61170313) (lf 7191376222523416) (lf 61170313) (lf 61170313)) (node (lf 54367883) (lf 14525357128752) (lf 54367883) (lf 54367883)) (node (lf 61707947) (lf 34414337038) (lf 61707947) (lf 61707947))) (node (node (lf 11278859) (lf 209257) (lf 11278859) (lf 11278859)) (node (lf 20905770115600) (lf 8950873744513078) (lf 20905770115600) (lf 20905770115600)) (node (lf 6128138514200037396) (lf 34423815796) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34557254353) (lf 12668048011312) (lf 34557254353) (lf 34557254353))) (node (node (lf 55915157) (lf 51211318) (lf 55915157) (lf 55915157)) (node (lf 50688695) (lf 8742245438120020) (lf 50688695) (lf 50688695)) (node (lf 114331) (lf 17618528405512) (lf 114331) (lf 114331)) (node (lf 34559355625) (lf 15964957603876) (lf 34559355625) (lf 34559355625))) (node (node (lf 10069198377858070) (lf 17062862794768) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 10353936901) (lf 28368257080) (lf 10353936901) (lf 10353936901)) (node (lf 62247653) (lf 12250873095180) (lf 62247653) (lf 62247653)) (node (lf 199939) (lf 17617732009002) (lf 199939) (lf 199939)))) (node (node (node (lf 9710085) (lf 220481) (lf 31193092156) (lf 9710085)) (node (lf 28595749) (lf 24469072926) (lf 28595749) (lf 28595749)) (node (lf 28105345677) (lf 34415141938) (lf 28105345677) (lf 28105345677)) (node (lf 16524545476812) (lf 14316506993684) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 9434636550935556) (lf 202101) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 47008405) (lf 30115151936) (lf 47008405) (lf 47008405)) (node (lf 111315) (lf 14313551046664) (lf 111315) (lf 111315)) (node (lf 65924851) (lf 27965603896) (lf 65924851) (lf 65924851))) (node (node (lf 48050839) (lf 54085198) (lf 48050839) (lf 48050839)) (node (lf 8740695583) (lf 34415120392) (lf 8740695583) (lf 8740695583)) (node (lf 114383) (lf 5991532539160588) (lf 114383) (lf 114383)) (node (lf 66975467) (lf 8390120394250276) (lf 66975467) (lf 66975467))) (node (node (lf 50676377) (lf 50364432) (lf 50676377) (lf 50676377)) (node (lf 8036082504795268) (lf 15348108648484) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62771943) (lf 8175849842965516) (lf 62771943) (lf 62771943)) (node (lf 198925) (lf 12668021796912) (lf 198925) (lf 198925)))) (node (node (node (lf 18616839) (lf 215373) (lf 17618542561342) (lf 18616839)) (node (lf 10562741395805196) (lf 7190827272011806) (lf 10562741395805196) (lf 10562741395805196)) (node (lf 28105870991) (lf 31193878588) (lf 28105870991) (lf 28105870991)) (node (lf 66970351) (lf 34398566420) (lf 66970351) (lf 66970351))) (node (node (lf 41754247) (lf 215423) (lf 41754247) (lf 41754247)) (node (lf 8470687255) (lf 28508203086) (lf 8470687255) (lf 8470687255)) (node (lf 25473621) (lf 8314800089090056) (lf 25473621) (lf 25473621)) (node (lf 125669) (lf 27968749636) (lf 125669) (lf 125669))) (node (node (lf 9857679021582344) (lf 65111672) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8740698673) (lf 14526153000972) (lf 8740698673) (lf 8740698673)) (node (lf 17622443335840) (lf 14315699587084) (lf 17622443335840) (lf 17622443335840)) (node (lf 34560931575) (lf 16377544472614) (lf 34560931575) (lf 34560931575))) (node (node (lf 117413) (lf 17070110579728) (lf 117413) (lf 117413)) (node (lf 14112034313) (lf 14523475451942) (lf 14112034313) (lf 14112034313)) (node (lf 6489413298765219912) (lf 11291506264078) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 208149) (lf 8386960908909616) (lf 208149) (lf 208149)))) (node (node (node (lf 3359904261) (lf 211297) (lf 17624181300292) (lf 3359904261)) (node (lf 62750379) (lf 25817546806) (lf 62750379) (lf 62750379)) (node (lf 32405562061) (lf 16795923703876) (lf 32405562061) (lf 32405562061)) (node (lf 12955629021876272) (lf 22322116646) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 39660179) (lf 51195928) (lf 39660179) (lf 39660179)) (node (lf 8668436978558102) (lf 8458293873776704) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 59093657) (lf 12250336224264) (lf 59093657) (lf 59093657)) (node (lf 66973415) (lf 6696735035905060) (lf 66973415) (lf 66973415))) (node (node (lf 81563) (lf 15420049113160) (lf 81563) (lf 81563)) (node (lf 34544640673) (lf 14522128550932) (lf 34544640673) (lf 34544640673)) (node (lf 120515) (lf 14316504896524) (lf 120515) (lf 120515)) (node (lf 34560930497) (lf 12667216490538) (lf 34560930497) (lf 34560930497))) (node (node (lf 46485157) (lf 8738251655375896) (lf 46485157) (lf 46485157)) (node (lf 31329723081) (lf 14525355555882) (lf 31329723081) (lf 31329723081)) (node (lf 65397481) (lf 14316505420814) (lf 65397481) (lf 65397481)) (node (lf 197927) (lf 15966836652082) (lf 197927) (lf 197927))))) (node (node (node (node (lf 75403) (lf 213303) (lf 13494536666172) (lf 75403)) (node (lf 15967658264712) (lf 8739488605966360) (lf 15967658264712) (lf 15967658264712)) (node (lf 11688645605233732) (lf 29985169456) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 29678187) (lf 12116141563924) (lf 29678187) (lf 29678187))) (node (node (lf 44898955) (lf 201071) (lf 44898955) (lf 44898955)) (node (lf 63275697) (lf 8458842287417398) (lf 63275697) (lf 63275697)) (node (lf 14872050501780) (lf 9638996088840) (lf 14872050501780) (lf 14872050501780)) (node (lf 34557252273) (lf 27963506736) (lf 34557252273) (lf 34557252273))) (node (node (lf 109205) (lf 15417633194038) (lf 109205) (lf 109205)) (node (lf 33468804761) (lf 14523467587592) (lf 33468804761) (lf 33468804761)) (node (lf 128715) (lf 16795505321992) (lf 128715) (lf 128715)) (node (lf 9024343486091448) (lf 34402760740) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 25677872795) (lf 13765120637968) (lf 25677872795) (lf 25677872795)) (node (lf 11428727301) (lf 29980442686) (lf 11428727301) (lf 11428727301)) (node (lf 64346853) (lf 14318383951884) (lf 64346853) (lf 64346853)) (node (lf 205711) (lf 15970880507946) (lf 205711) (lf 205711)))) (node (node (node (lf 39129733) (lf 202053) (lf 16248963387452) (lf 39129733)) (node (lf 16015909) (lf 7893827524258846) (lf 16015909) (lf 16015909)) (node (lf 14321218848908) (lf 14526164535352) (lf 14321218848908) (lf 14321218848908)) (node (lf 17075330639) (lf 12114507882516) (lf 17075330639) (lf 17075330639))) (node (node (lf 73231) (lf 211321) (lf 73231) (lf 73231)) (node (lf 64320165) (lf 27432884296) (lf 64320165) (lf 64320165)) (node (lf 111255) (lf 13078211099656) (lf 111255) (lf 111255)) (node (lf 16271074901) (lf 26348652604) (lf 16271074901) (lf 16271074901))) (node (node (lf 48053911) (lf 55674452) (lf 48053911) (lf 48053911)) (node (lf 50691767) (lf 15346491738124) (lf 50691767) (lf 50691767)) (node (lf 24202299619416) (lf 11291505739788) (lf 24202299619416) (lf 24202299619416)) (node (lf 67496685) (lf 11704606938150) (lf 67496685) (lf 67496685))) (node (node (lf 15418974878872) (lf 55617552) (lf 15418974878872) (lf 15418974878872)) (node (lf 20746823) (lf 22036641828) (lf 20746823) (lf 20746823)) (node (lf 64872167) (lf 14319994570764) (lf 64872167) (lf 64872167)) (node (lf 203023) (lf 8597654826151984) (lf 203023) (lf 203023)))) (node (node (node (lf 37556871) (lf 213327) (lf 34414361662) (lf 37556871)) (node (lf 46487183) (lf 8457464676646942) (lf 46487183) (lf 46487183)) (node (lf 7825252091006094) (lf 31999188028) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62772943) (lf 11704364717092) (lf 62772943) (lf 62772943))) (node (node (lf 14177456166022) (lf 99875) (lf 14177456166022) (lf 14177456166022)) (node (lf 5588619561984091158) (lf 34145369166) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 25473609) (lf 17614501858312) (lf 25473609) (lf 25473609)) (node (lf 33354359) (lf 31729991788) (lf 33354359) (lf 33354359))) (node (node (lf 24872563337) (lf 13770118172736) (lf 24872563337) (lf 24872563337)) (node (lf 21998972991544) (lf 16247763818508) (lf 21998972991544) (lf 21998972991544)) (node (lf 58987) (lf 17614234470412) (lf 58987) (lf 58987)) (node (lf 34291445439) (lf 17623368126502) (lf 34291445439) (lf 34291445439))) (node (node (lf 20217226609670) (lf 21246262296) (lf 20217226609670) (lf 20217226609670)) (node (lf 11547632701049924) (lf 15971282112550) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 12674635349150792) (lf 13078212672526) (lf 12674635349150792) (lf 12674635349150792)) (node (lf 218393) (lf 17618538891312) (lf 218393) (lf 218393)))) (node (node (node (lf 9293624183622660) (lf 218465) (lf 34423808116) (lf 9293624183622660)) (node (lf 62750351) (lf 28501911606) (lf 62750351) (lf 62750351)) (node (lf 16522794081484) (lf 31733948524) (lf 16522794081484) (lf 16522794081484)) (node (lf 32409246441) (lf 34403336230) (lf 32409246441) (lf 32409246441))) (node (node (lf 7400970914441363) (lf 15419375140888) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 94777) (lf 8458843629594688) (lf 94777) (lf 94777)) (node (lf 8741146621743256) (lf 13074970474504) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 127609) (lf 8385584908751908) (lf 127609) (lf 127609))) (node (node (lf 41760395) (lf 15421668114516) (lf 41760395) (lf 41760395)) (node (lf 17618139963552) (lf 15349983509524) (lf 17618139963552) (lf 17618139963552)) (node (lf 8530729332999330) (lf 8596687921632268) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 67498721) (lf 17616926699562) (lf 67498721) (lf 67498721))) (node (node (lf 48587431) (lf 27420301336) (lf 48587431) (lf 48587431)) (node (lf 7614145052117128) (lf 29985166378) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 120427) (lf 17615845613582) (lf 120427) (lf 120427)) (node (lf 207143) (lf 17623371272242) (lf 207143) (lf 207143)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d9854a87c83c516dc33e66a8ab61dd8b1e16d9a352adcab668e84c28884ab70cf99aa0e08ff666e8ab687f99f288c9a1e16e8c0a67384be65880b20f18ff2467902e2af85493fdc4b6133a206673477788c9a1e87f99f21dd8ff616e99ba1339a3a2d7840668c4ff70cf99aa0e0a22a68e84c213384da67399ba65880b204c844e403917a3fd83b588acaba87f99f20cf99aa0e08b6666e84b613299ce6588132113900e45e903215247771dd9a360cfa22a66a43a70e083a51ddc77688c9a1e87f99f20cf99aa0e09a0611999ce12f84b665899ba02c85ba0f18fee4668fda0e940070f180061136233681a25288c99cd894c33e66a84ba393ce4e678624f04f845188dc5aa2d9a235892c14e29243bb0e0904a414919a4518fee3f883ba0ed8ab200083a5891c0ce269619725d897a86562433e991463f8623f378a23b27c8bf639162370e083b988cc33e11999a988bcab60f1622b1269a05421d0ea42162273cc8fd9888c33e66a99ce1199a05887c866292621b1e28809885c862292620f2d88bb987fc39e0cf99aa6818496119849a87f5a2b1e3804d65bc70e24987451ddcb3e0cf99aa014807601b806668a996e652871624d8775393c47e6814e3f38f897a393512745e91253dcd19e3dc62073029a393c9cf2600562030e185a61524f2f3cb80150cfc33e6788392681848a116848e87fd94a6739a3687dc13e8805a431c78a49661cce22ec565f30a8a49596d16a4679121203c80e14b56571c5877721d8775594c70e2c889261d2502b2178a493f0d19a40a4f570aa8f563f0517328f88813d1cd8a0848f4645d511b1c58775402c0de2694f531c3874a3d3cd8a3cfd0823cdd14645c4f334668fed3cacf363fd4d5f2b08f4e4464d5b3048c16292480f3fb919a40843eb2bf804e0fa8afe0138df61ecc28217d45b739f9a4116cd19e402433f0fb833d151c1ea151433f10399fa16c9a1e66e85aa0cf9a3e0e1880e65b841615c9a3267c8b6207a854640b8f323fc83b916cc4ba673833e68f857267c99ba0e1840e67e85a6203996e07a854640b8f323fc841668c8b62595433f66ea1fe0cf841668c433f10399fa2d88e0e2c2880e65b8d5a2ee87a28838d8e4598f2a3fb840e67e8e0e2c2880e65b8b623568bba1e8a20e36391723cf90822ec85b616c85aa87d99f235e833e32487b268a4c931c5809e2d4876d1ecc80e65b87a28838b0a59696521c380721ec87a61d2896a4388f5243091ae3248c4a68d4c9344e910a3358b622c283865968b4631b8bfe3038c1a2b09a3a6738d5e8728e9e3248816226565787284d2658433f203996e20d833e68a870e01c87490cfc40e67e85aa687880e0e4965659787160278b521dc894227789d6278a21668d885e8818d722928e8666186da0cf837d885ccd63369a4268e86da884ceba3c8620f247892668aa20b1c5809e2d48771356c40e67e8e0e2c285aa687a1f667c880e65b83924488f3245a8d8e361891e2498d5a68a87160278b521dd9a068819a3611d84ba6736207681859e21d994a11c8562673803e880cc1a11461ff66e8386203996e10399fa1059a322c28e0e2d8a202247892668a87160278b521dc87a22eea1fe4476203105840e66e9a322d899fa383838687f8b0a4598d8d3eac3860ee4f473d18fa987fcf2a3fb83b9401d19a40161fb3068c6d87dc40e67e85a60e18d62203996e07a854e40b8f323fc841668c8b620ee480f105856e1619a3267c9a3e2c2880d87ccff287bd19e40b480f358838e10399fa0fb841666e9a321698e0e36191663ca8fee40a880e002854d87ac97e17d61e72098881878c9f620261df85c831d876c9da25061d73dd907f45e907d874cc2e0548451444cf364448ac1873c9d62a961cb0e280b20ef61c73e1a1c346a8fc586fcb362fe61bb80aa07a1aaa0bd86dc0aa2d883bd86cc44210c8b3a2fe61af25c896e0bd815229261ab0dd86421c161a72bf8ca231b61a336f8e1e867c6c6866d1864629061865ca6a2a68a963b08a3e22e50a345690a1864ca6a234881e22f618f0bb8345862d6a65aa89a5861e17e3344d6f2698a4a35b8afe39b8df90bec2fa0d582fe013480f2d883c1200c80e25d8801860c71621b8b5208f877585fcc223078a4985ec82a2928c1e232617727d82d585cc2f20bd804d434d0f22f0d1a24344bbf2f08ab22ef616f205884185ac82e23261671a79595256c9662568e9d858ca6e1e1881e23388bd857ca6a2368786231615b1e18a6a23688bd855ca6a2398aa1854c81e21e614f3f191aa3ec42df3a78fd244091b50b2c2de25f82c9852cb5e3028c8d0bec2720be8355851cb322fe61433168c6a2bf613f047880584ec9d21828e1984dc66e8486133268897a047822a84bc64e0b5612b29689ae2938a85849c2ee0d26123097832d847ca52210611b68e9a3633799e1845ca5a2718a8d844ca52843ca5a29fc9c629f5aab04e814229259476aa806601799456aadaaa01599a5842cb1a2ca9e6d) (ReplayFast.packedGroup 6 0x88fc63a88f618f29da18d85aca6e85a47671c587651dcc7161dc4d772458d7507fc91a07f4aaf29a8aad2a9ca6a2a94aa329a8aa1252c90e252493f243893d251c90e25148331c788311dac7161da476f1c5876d22fca6e22f479f1c6879d114c39a11448c329b88c122eca6e22e48c729b88c5232ca6e2324ed329c8ed13b0ca723b04ecb29c8ec966ac33e66a45630e785610d4ca760d4612729da1250d1ca760d1434b29d83490d3ca760d34ec729c8ec53b3ca723b363b7279a3b51a0c35e1a0635b397a3598c0c6868c0626f379a26d87dc39a87d61d30e6a1d1855c9e685563e305681dd8f7c27e8f6c6920d5ca760d550ff36890fe38f4943277890e08f89418f5c78a2694f570ca8a1e2264a7f2718a5a0aaa2be29f4dab271a12a3d5910524ecefa368893a3a1a3c68e847572438daa1d55a1f37b9a1d8f4e3c68f28e898f3cd96325633f243823e8cf63cb314a3198f1cc5e36b8e918f0ca6e1e189a58efc0e61c887fd8eec92661363b729a88e62a950b744090b58b4ca6a8b44a872968a858ecc2aa16e8e1d8ebc8d221e4cef38e8e822e58c3633b619b299824a0cb515729c9062419918a45691864558e1e33d8db631c8ec11aee19a1ae63ab3688e418e9cfb60aa63a33998e622bf639f2918e8d427d18a427639b8af82998e5cc5e3148afd8a0ceda397a2812aaca6a3c18aa946ace1e45f91a746a8a624698e9d8a0ca728a0503345e90318e4cefa3978a72376a2818a5cde2368a29568eda3a25589520b7638f368865638f638b3718e1d8e1cc363a262af278a2ad24bc90a24b501329990118dbc9de8db63830e4858d8dfced63768e418dec7261ef4f4300590ea3d062cb299a2c98abcdb28a6612309282a1436ca6619ea12142ec7868ab42cf26782cd3eed0a23ee507344090d93e6d0723e642af46a90b90a6c2ae25582998ddcf068c2636729ca3658dcc8ea222636f2438941759c90e7594b8f2438b8d8dad06e1b263673b68cae3b2636345691558d7c97e2688e4124ecdde2f18e391d5c75624e635b29c8ed63768ec5876c90e36ca1d9250cd9e250635741686c58a6c90e8a6502f299902d3fdc6263fd42df29882dd17ac9d217a62b78cd8e1988cca6288c4243090a2b58d4cf0a8d3c53a1bd634b2078a498d1c812292634305d831d17ac2a216e8e19179c5e626885e98b6e2da38442df0b7832d8c0cdf229c8ee28c0633f36c89418cec81e24162d727b826e189a2d5404c32e40486c58cdcbc24606333243a1d98cbc90a1c989298cac07a05e503b46a90398c9ccba8c6632316083158c7e26245f50df46a90de25a631b3798dee2bf63172cf8c6d8c4ca22893630f243822e27889418c2ca6a23c89e62a8506f41c906d8c1d1b2431d15a43163033978ec58bfc0f60aa62fb36c8e858bdc6460b262f33c38aa98bbc9ca8bacbaa38762e329a83628b846830bb86818b9daaa01362e309f869284950ff2f190fe8b7ce623a162db25787c58b5c22a0b462d323b8aa143fcbde43f8afd8b3c9620a7628b03d829d43fcc523998e812a0c9be2a04fc7416906a46a91023f190fe8a2832d8b2ca7e09291060cb8fd741c8fd58b1ca463a1504346290418b0c2a28afd0f63edd18a3ed62bb3778dd62bf62b7088804d40bd02e0cb62b3416906a46a91023f190fe0cb8a0a2a1622f19ca22e896516f45e916d8abccaa22e627b89e8fc58aace6e39a8afd89bc91639a8d753f4cfd289b86c18a9c90e2505d671d3893974ddd661ad9d358a8c90e24e629f44090fd8a6c22e250629718a8e418a4cc0e33f83c5853e14e0a8628f29c869e32b8ecd8a2c9562a1628732e8cc62bf628332b8ec1327cee63768a723648d9a3978ec2325cc963278afd89fc9fa0b45a3b2989a3989ed1aa43b468329d868209f834968eca8643b91aa3f191a668e627727e99f989cd0fe89bd10241a596329a8372658626b27c8bea392626709a804d3c6ca6a27a8f19898d1aa469625f3198e89896ca6237386723a7625743ba129894c22a0c5624f2988dce19e8e9d3c6c3763c662333a7a22f46991aa41686bd88ac226086804d888ca6a658620729a8aa9873c7862024f1b3c68aa968fc90a26b8932434a12968ec32e2598e9d658c9ea6585a3309982d1687cb6e3b059fb09b82d167ccd923668afd66ed1023f459633bf8aa940dd0fe440919140bc6be404cfc646a90593fdc26e37c85ed3fbc66e1819d653efca6a8734e4f276893d2e3c74e24f4b8b18389d20aa4abf03f8ab73fb919a3d647772e38b8a26940070cf99aa0018e4d16ed19216dd1023ef43c72cb8c6d0e0c39a893400787f99f216d9a3e358833e66aa23268783820f199ce00199ba1328ff66588132113900e45e903215285a20ff99f9001c3c6673a1fe67c85b668f8d620cf99aa88c9a1e0e085ba15290364518ffa404877665884da68e8c0a2d980051ddc13202ca22e11343c787f99f216d9a3e358833e66aa232687838212f84b6130996266e9a3a16e80b2)) (q (ReplayFast.packedGroup 6 0x99fc62e979667b0078121906cd7a906640714ca40599dc14a013667314ca5e999bc8e232c8d51942c18e1dfa50999acdf29916667187a66319fa351997cd7a42aa139996e12a995e31243b665323588c18f3e3ce3b04c978f28c963b0664f0219119992c62e8d3664732b8ecd990c72221f663f3c5a63b18c853a978626b3c5a26998dca4698cc8720c7662f89ea12998acbd68e866271a3a359988c9a20d565ff164859a15583aa97f804d987d04641099ba436d1ae436661b0f28435985c10e046804d984c3ae10d660f2f68be62bf4f4b3d28015982cee23978e85981cc0e2bf6603007a5ff05ca1dd97eccce3b46553063a55222765f7074832a05682e20c765f306381d197bc18e0ca65eb43d8fb643b903a09482a20aa8202039859211085420ec85c1979c5321bd65e319f86f5977d08a3fa65db2fb8e3d975ccc232d8afd0bfcb421db41a70bf81a60d1479f1e789a5974c18e91865cf1c88885958e5620ca65cb26581fd971d192970e29e2a165bf19382c996ee5260c765b7266880996cc78622e65af8a9893e35e87228fc65ab8a78a898f2cc5e8f265a70248769968c9a20b4659f2908881966c092965cb4a1dc659327e8bee1998e49963c7722d08881962c356961c1a206b804d960e39e0c5644705f88d6207a44595fe1720c564eb1dfa4e9854c8d6854657b0f380e195dced6397a5733768ec195bc97626782d595acbe22bf656727e86660b561e731988ea05ca1e5958c962226655f35e8e8d950c22a950655b2e58e11955cc7e228889e258a5532878329953c78623f654b3318cba67c65473038c6d950c6560b2653f031843594ec99a23265373978eda928653331988ea21ea52f28f8e8d94ae2c22a16527024876d948c24a063829e924cfb6924651f04d8179946c2f605e647f237a47d945c9e62a965130bb827e943c6920d262cf1f287c6249a2cd8e9e3a6924650b1f0909e924648b2738d7a25287221f2a48a1f0650728f8885940c3da37d8b9193fc0e620164fb0ea817993dcda238f64f302f8121933cdbe93364ef092a4eb0638a5d939cec63b0866a31c8336227a4e34318fcd937e3a229264db3a28e862928b3e3058c6d935c87205e64d32598e19933cc7e3a664cb05f81d1931c99a39264c3188a40992fcc66897a3c628f888221e80921dc64bb1a4a40937acdea1568d7592dca1a3a664b32888e9d92bdaaa05e6313870a262436e31243664ab275a33d929cede397a4a337c86963b1649f2758aa1926cdbe3a6643301f812109dc27690c649705ca469924cfca4308a5d923e46616ea139922c96238382a9921c07a05e802e048648336f8e9d8f6c17e8f6638b182a38991fc78622f647b276a33d91dce5e3c864738e88e8591bc4fa10d646b209887d919c25218282a9918c77e226645f2eca45b42391218b6cbaa8b664572d485993d5c2823d5645327a8f122a8644f27a8efe2a8644b4468b422d28e8d911ccb223050d34348929910c92e2f0a43f43c8a8509cc272013643b27c8bf6467d19e201643703987c190cc55607f642f2d2876d8cde33624a642b20788b9909ca1e22664232a190d224c641f2528c92166641b30d8e91905ce5e3b264133d09095903cb361db640b0f285f51ecc3d61ec63f38fc8e11901c3ca11064033c98f9d8ffcc2611462b30aa8fb68ac63fb3978ec58fdd0362a363f325787bd8acd0f62a361a7870a18343b8a8d85ece5e3b05a3f2058895468c56e0fe85f1467c99a391519b026876d462c3ca17951872158a4945ec3ae0ea911945ac05a08180fe3cb8f5d456c07e021893d453c282451c0ca2694f5709d804d297ca5e3d5513b303a1a543fcefa43f5133296a2b13f1ca5a3f14f532c88f510beca760be512f2939a3d445ca6e85e5103023a18142ec8de42e45470e385450ccca660cc43b70e183b52a3ca5a2a3454f0e3854d152c38e15245530e385510efc3860ef444f0e2844d1d0c70e1d047471c387451d2c70e1d2489b297889924cc90a24c492b24289292a2ca5a2a24e9f2988e9d0caca660ca433729983353a8ca623a84e9b2988e993aaca623aa48a729788a5228ca5e22848972978895227ca5e2274f974408f953d8d17a3d8508f467908d3cbd19e3cb510f467916941ed19e41e4fa34678fa13f7d19e3f7510b467913142cd15a42c4f934568f9125ad18a25a50ab4629185415d1a242a501746890153d2d0563d250eb415914d439d05644b508b41590893e0d0ea3e04f6743a8f65414d1464144fa74518fa52b0d19a2b0478346687813c9d19a3c950e346691393ded19a3de4ac34428ac1425d1162b0508f4438ac1289d0e6289496b43889691e0d08e1e0509342487813d2d0961e040173d280153cecf3a00563ef2d883c30e183c12a0ca5a2a063eb097832f299832d759c9da75963e70bb835a09983493a9ca623a9613b371a13984dca6684d5a1f29c9a1d8d9ce5e8d962d70dca2d589dc63e89d4e4f2438e4d8bcca6a8bc565301c9651) (ReplayFast.packedGroup 6 0x29c8a6a25c8d02a3058170c385995e9d8ca60584665e962432648a7229a897234ca8c15bfc6a626489965bf989e5cce89e890a4095bfd6fea3797325cf68df5bf86a6890973d5bfc6a629a8a76a3a96fda1bd832635c48e11698d5890c622a2756ff1a9899229a899629d8972a1b837ea24828a0b596fea27840217d56ffa1b8992265840210b85f663484125bf978a166858a01b8d6a1588b1207883a6890820da1be86ea376883a209719a35e8d60e968835ca84565c85857637a88261558d7635a1f65fc68f31229831a3bca6a29da8eb193837da39e8e65a496a211f967da39e8e65db848a5e068e7120849660a643f272a43da38ce463c868c33c88e7e391689ba26a8c1a33e8ce127849662e68832648a722658a76a2068df60c987a1ad989da26c6a6a2668db3e88f5da35cf663f968d32b68c6da33d7821289799a32ca2a3a368c715f8e85a30ca2e0c668bf1408b863346873a1ca899a2ee856343a875a2dc0c602f8509a25e89663256cf06396cda27ca7229da89ea2da88a55e68b7a2794ed8ecc24a8ec68b31b586da5d6683f2648996a0f68af63786ee5cf6807192a805a2ae226a18686fa1b982a1aa98215ccc6aa5cc68a73588d85a27ca76a27a8a319d867251b689f29c950e29c8a7619b94a5a26ca2ea24831da25d8961ad9855a24ca6a29d822a0df688f5ce972a1ad9731a22c67a522688702aa851a20c6a213185f1a1fc5aa3ea687b02a83c1a1dca2a29c8a6a3c88da23a3687329b8a76a0c686f1ab86b261d686b338a8672d78bb5a18c0b2a14685f031804da16c0b20ed68572db8a6e29c8c0e33f8cd1a14cb660ef684f04d81bda12c622986684702ca8432d883bda0fc61e17d683b28b831da0dc5860c7683304da81da0bc2d60df682b0efa8272eda8234399001a07c0be06f681b27ba205875c06a1d0a1d605b40df03780d222f68173c2a7eda04c7e2324680f03f908a3da680b0db8321a01cf028ea61a7063a1a60cc68032778d9e8a84ca3328879222e47eb1fa8b360218771467c9f24674e3b2cb8b3e38e67ff26f8a8d9fec94e2588a8689e832d9fddb0e781849e7e567f32f88e45880cd6288067ef306a7eb2d18c6d772ddd27528ce6772675336fa7519f9c22e24f67e33428c6d9dac9c29da8a8d9f7e36243e676b9da90f99f6cb422d28e919f5e7d67e89e121259b299f5e7d678f84826d967d711f848a6af67a79e99e026c084967c767a79e984721199abd9e9e7a678f67d39f49e2a11a9b519f4c4721199aad9f3df0a6bb849677c679316681f61585ffb7fea7926b8846e6a8679311ea7917fedb5a78c846a7c45feb7fa84721259df97fadaf61199ab56ccdfea6cc84a27fe67cb11ea0719f1cee297967c3489922e8c665e7190a5e59efdf521199e699eecee29edce5e3a267b30eb8dae16367af21c88fd9eacf9a44167a76d9a7a311a9f1d9e7cbaa822679b0dea2f19e5da821199a7d9e4c49e77a678f044a78b041804d9e1c9d688167830d7a7419dfc9c22a1677b227a7772808a859dcca522a1676f13884399a4c9c603d8a8e8afa465916e45a2ed66570978dc6270867a9a5a4039958a858fdc05a866833628582ea0b980a625a82121c4a401355c8ea3198d558bac9c28fda2e92e3c9da7598b8e35e82029a445c30e1838e170676b8d88cf13eec78e1ff47cb2748baa03d82aa3ee87c99d9c9d20a8676328688959a4cdc69a4675f2fc88099d6cbce9d5c3d22e46753386a31e3a6482f20b804d9d3c9da2e3674b30588319d1cada2fe67430bb83199cfcca6142565f114a1d2597673b8c68ecd8c9e2aa3b1cec68c98ec990fc726293a16e415a43d9cdca3e21e673325f899e201672f3c2a25d9cae27a8436423293a4219c9c35e9c8652b29389ae94a67230bb83159c7cbb603fa71b3d991299c5c8b223f6713205889d9c3ca3e3b2669f094a69d09cc27a09c670b31c8ec10d4c68a0d467072ea9dcd9c0c1ba0d362b71c9a2b624a66ff2ba8c6d9bec68e3b3614f097a14e8fa65231dfa5219bdc45213c8e6e3b466eb9baa6fa9bd9ec61259ad99bec456120847e6b866f7119846a6c366eb9ba9e066a7847277866eb9ba9a9a1229de99bcc456121847e7c466ef119846e7e566eb117845a6a866e707b82859b8df9e6c984727b766d3270a6d19b7c8f635466db0269119948c0f694866d72818a859b4c9b627494559b3ca5624c47d31fb87d22694b772dd8b7226966c79b188bd50ee6ce9b289c227489ca50e66cf26b89ba26c94399b2d45e27196299b1c4fe22e66c341588499afc46611f9ee19aecc6605e66b7373a68b9a28a858b0e2c284466b309482a19abc72624b66ab9718e199a9cdbe37193f1554cdbe37195519a8c9d242a8fb638789660a8669f09294819a6c8e22ab66972828a060b7669309485e96ecc9e68815a4f69399560739bb11d6c5e615b843108ec75a08e8e4d993e64e1fe668f319a15189ac632378a2699a2d1a643b668731988799a0c9f22fa87f9))) (q (q (ReplayFast.packedGroup 6 0x38750b7312a15a857881231c884a42da92d809c9d28ec5b3f2a7a0226cf8e7e595830e8099c938068926724693f05a8c4a2138cfa42dd0b645763fb3b7a3f9a4ede0e9bb9ed979cdf5a824846679c68eb08aa8e96fcdc166f784666fc69377bd8e0e7d669331c68912269692f3128cf1a4ad17a111629b64689e290ba299a49db262499a71a48c26207f42d325b898a0b465a325ea5a1a47c26a038657b1e3a579a46c39e0e585f1a45ca460c6603b7e29f9e2499c7d0b3c9760b35c9780e9c96249a01da44c78e038690f20287fe2cd9119a42c2f608a864e8cae32a0b24e230bc839e1588af685c4e173858952388690736fa90331f8ea68c1a7118cdca5626d8baa1c9a33638868ff1a58df209b863690268fb166858a35a8561a3cc1aa85a68ef19b9351a3ac11e96f68e325d8aa5a37c23e8a968cb298a2624378a12920427b295a6ad07bc27a07b804d9f0cdf29f066f7052a6f5923c9d2923576f19f976da22c672a2266ef115a6ed9b2e6d29b2638b274a389919c9d291947831c48781424c7124245d3729c9d3524dcb4a24d50bb29c90b9910c9ae293a441a30c9d624f681b0dca8199e6c9ee9e6475727687559d8cc7e9d88ea120bc8c6230879620b68bb0bb835a0c568b32a0a8af43ea36233e689f14f8ef61bd5a330d69a31634c84e634a12974dc9121c689fa37689a51abdd361aa86ae74b6893765847274967c71a3a7c5a23dd16760847676f68733c08da23a4683b7d09fc6116a071a0bc9c626e92fd9f9c15a0c8627708aa2758ebc7161c7a3ad9f4c9d68a867cf08f8db2960678b08a83219a1ca460c566832918e8998bc7161c689f6201656b9f4a7cd8f8ce9e8dfc9660cb62cb14f870589ec3a27fe849a7fa584b29c89121c68df2612592f23587161c7a685649ca02227591b278a7e5637ce5e29c98d71c789120bb8a49634d0b243e58cf1c5871e3198885625c7161c6a68161ec9fa8a55877277893d615c9fa244871a378984b09b89a560ce62e0cb57f336889fa195a37d4b0d2c21c992d15f8c60e9d957bb8f8a1dd24dc9361dc4bd72f5a569307cb6e3078afd5e9cb96a12579b89e83315dcca06288a2c95dbc3caa0f57671dc88795cfd64ea39967687d96ff5bf973e5fa847e5d9573f116a8715bfd82a5db84665f556bf006802e05e5677a37967611f849a61256775db848e5e656570248b4259545d359385d2a39967660a976e119849a5f5a1f6612567759385d2a3996765e0845a123976687d979959dd64e174a8e611f8456a37a1f65fa45d329a8a7659da8ea5cf96765e9964e17496bea27989e5fc845a60c56bf2648a6a2658a7625c85f60fda82d174d73e5dc857259d97a6a0e83aa0eb83925bf964e28b8a2a2648a7229d89721a897ba174827637a924a01381361428c9a5af8e42a2e8e45326cca63268afd5cfd6765e9a83a0ea8a2e29c8a7604f973e1a897ba09da3215cfd7a6a0ea1f6593a8ca5cf57bb29a899629d89720df81060b557a7a2496755dcc99226597725e985eea27989ea2c97f15e9c99229c899629d86a25e2c3ca17c5773593899229c899629d973e5dc85f21a856ab627a8f25aa5677593972a5ce9676116848e5c8a1f65d557735938a7229d973e0f286a15cfc99226585eea279832635989d5ccd72a5ce848e5d556775ca973a12296755afca2a29c8a6a5af564f59384ba14c85365e297325e9a88e166a892a3057335e2853614c964e1358a7229a84165ee8f226498a6a29c853214d978a10597ba3c897725cf973214696fe29ba8fa6468e0e64b857261557bb2648972392a88e39157735e2853214d964e12e899229c8a6a25c97e261d84665dc9896105a88ea38578b14c964e12ea8ee103a8c1593d732633987a0ff840e10a84265ee978a634a78a59358cf14d85fe25ca8ae5cc98dea23899229a8a723c88e4629b8a6a2fd890263368fb5818c7e57d68af5cca8ada2cc4725aa573f5cca8faa2c973e1bb98dd5cfd7325cfa8b3a2ca8fb5bf8a7255e68f729b8a6a9eb68cf03981dd5ccc66a264899614c97315afcf223a1567fa3396a259f849a5af571b5ce97561269719a26ce7e166689730c8afda20d72a5ce847e5c661b70e1a1b5a1dc98e265a5799e2c3860178b1286d975b88983a55bfc6a629c8a6a29d96fe1a8a78a189837e5d663230e684522bb804d5d6e78aa268a2e28a975a0c5a32215e8e8e87da881a1cc4565e0575b9e2975aa1c8a2e28a8d328c88e8da1cca7629c86a65bf86a29e2862618a8a6a3c886a629a8a760df97599e2c6a69e2a87214da8965d6a8768908416a30d73a5c884665c668971a98a6a2658a7625ca8920df82d6104859a5e9a88f39fa875a1ce78a265899229d8a721a996fe1a883ca17c8a6a25ca896a23a8920df82d6a1c850aa2ea8c2a12a8cb15ca8c99e2ca7629c86a65bf86a226589920f285f2155839ea26813e12e8452a238aeea2686a629a899629d8972a24837e0b5807a9e268df62e982a1219781a30c992) (ReplayFast.packedGroup 6 0xa70c78e0438805a6fc3ce10e69bb0638899a6dd38e19e9351a6ce9b275c53073719305a6cdc460a59989a6bc3ce11069ab5518df23d5804e0f885f5a69c07a8b069a32d28092446696f092a5eda59c5da17589a5a57c57e436666b1499361998d40a182950180ddf8280d8ce280b660b25c8a49971ca72874813e2928e6e1145eff1499381535cb3e2d08949325c9b6272960d17ac78e202453f4c0853e32585ea080a66a097a112182a2be9d945eb5028c9618289d214f820217a9efe57645eb182825e37194d617a5eff19ea14d325c53e4c09efe32593da99993018b0c13e05e4c97270820284490f63eda12243ba262325a2c219a9772920868e5434c9784489c208090f63eda12217fa66114fc53e526a5c614f8c964c050db8cca95d325d40a4a392863c2a3c6436a60a3978c95436c25e576867a3f28642a584fcb3f290d9a58c60a37190aa410a13a16f8d7aa4dc542164689f7c79ee211f9e019a9c79623246cf1b39d955e9d7a638465c714f9eff4c0a66654058d37bf847680c4b6b052851129fc1b6013453f29f93022da98d214f93bd634d8d297189c2294a6a5634c9c22948a8653598d1971e5c629489c290095969a4938d971e112a5b90f5535cd7a9824b6b29f9302a2793be094860a2708a522daa38a84e8b9635ea3323c28e863a48a4630d831e05696562a190f243d90563eda4669d980e620088de213884a24988165354b6b294a5c502ec90a9b3892a43781ea1cf80ba2da820e3e89091a27c53e99ac9c2294a66a35ea60a9a9666b14f89c2294a66a9a9e402505666b2708a522a198d337189c243d90aa6348e1914fe11243d90aa8e2a13a2708dc61828b9635e853e190a5e994fe53e11166470f285058d4c1823d2630336ca41d29fd30229fa3028d461eb25ea1e994fe53e048635320d8642a59630391e8a7d8b3e84a15c85e5551c2f209d535f1a3a64529fd35e29f94954d7e35229f935e36f89c22948a8643b940653fa262187a3014d7ca524d78686573535f2708a8643d8fb654695464d793ea03d824a0aa98d317fa2cd29fca7e36fa6666344a7f8d4a66a1878a7d99ae3529988a7d4fccd7a4344a7f9f195264da93f203d8a7d8d4e6668d4652ba4d9f4d93ec67e1bc4ef704fa4f91a1c6863bda66983ee07a7d2847683e46ff14e86fd8d4e3524d48dbe2578a522708a8643b82ae870a7c69a994863c2a4ee54d86422fc88de80a8e0a83d635329489c22a190ee89898d24fa947a190a2ce551a303a58866a8d462cf1a3a89d634d3529f193da3c28a522708a8643d8fb642aa2ce19aa3023868d7a3a48c3605a98d2249a12251b630317fa34d8b3ca8643ba26251ba9625434c973658c963a262c317fa3514c0e3024c0953f0d682ee8944a7f2708a522a190f63ed909e43487268b387c2383896229f53038c0930255c530736f95554c0d53e4c093060d7a72608da7821a281ed54fe52a9c9953e08089c208f945a18282528b0553f1a0823e54f652b9c9a9a2080940e182825294a69a31a0950507bc2ee849834e04d81eda67c22aa66654f201a54e200699b27d826e189a99704782d5a64c6360b563038c09571a63e47a59588018bdc36e08aa2f59b6cb429b6698b1c9a0e1434c7264348a85a61ccce3b48a3ea60c8c22328786241697f03da489a5cc5321d6c3ca1d6641f8a989da90766732e5a671a57cc9225263038caa301901c392162632b20d836e08aa252191a80a0bda32918bc62e90163038c0949da56e7ee3a38a4639983820c7690f18785320f2850614485e605285560468f5601385f604381b625e88fe1e3a90d046c11a0ea84318c0d40ea56a95e50395d209289d28c0883684490ee43d9106870a26242a8fb63e6861e5788dbea58866a4e185320f285e6156a976a5c832a0b88a223a68c721448506052a97a0a780e61d6843293e831da5ec24a080829697d69730f292964a7817e0638512140a97256d697727482aa38780e62e58441a5ccc263328afe98383aea12695f527a95e503a95ba5695d1a5be65e982695b844a96a578a60a35ea959a5ae656541695fa57940da59c23e36ca41da57d58e574a11243b90f6441a1c20ab8fb63e689d2a579385a58d7723a7695f4a5929e092861e03da4ea0a795b6080867e14c83ca97d85e605f855a1448cca32f8afe36b83ae166695b43d90aa84e9505957cc3695769578d89065a28c66e54354a7a2894a5a53ce0e1b161cf27988da873604375e8a9e810670b418906642aa3623868cf236da709868c6764698956868648f9388899893e1c2898a94d88cc66e092860e923a13a45f9196870906e893502f19d902e288a231893c33607286c5853c2520a8a14e3ec8a22898a24da54c1c20ca60238089d71a51e94676251a736f86761b190124168a2246966c31b190124178a0a287a6c1a53c676310e482288a19930ecc4230e908da52dd327e88a9e7e369478258a9e81c602380c8a9e8086943870a2620cc8a2292063b3274860e)) (q (ReplayFast.packedGroup 6 0x2f090a2460a3f16a2e19e3865a2b205a5d15cbc9d68a952cb1c69a29463d0423f250af06392c91f2c6221ec45bb1dfa4ed16dc9d216d860e42b85ba1f28ede3978e863a28d7a2cf8c3646391c647285229c286c619a8ec5463cc363978ede18389d214aa2329c286c619aa3fa3b28c0e9f047cb335860e0928a6a20da4aa1f2852a469a662573950e463816a31286226ec98926d1a0320c1830e595a4da39e9c95463e4aa5738a6a20d816a31286226cf9a8a808972e39d8e7e92b823694647cb183824a463938d16ed0ae18387ca3b78e5e3a18d7a16e93728cda4aa4df45bb183824a16ea23292994f11f2d0ae183824a92a87ca36f86764698c4214a917e8bb93711f2d59657387ca4e3518f14891a542bd0ae8dd938646395e23b78e5e9298e865418d7a88c518f183824a14791a542be4aa42b8ede3978e863a28d7a36b9d6e88c918e88c8c529f0a28175bd1c6472a5364e150af183824a0c9883675b8dbe19d91a6310917e3eca3b22e2851e4e193723c187baa7da01e42ba0ad75bc24a20d938e57895965738f0603d8726a7d8b8a8388fb2238a1c20aba4ea56f518f929950542bc6221a84ef3295a32d16dc24a27485b618294ee92a956a42b95724db8ef2557918e559881606392ca55e8ede3978df293952cb31fa71243290c63f591b20ca8a22926518f279a4aa55a860a53b85fe491924a20d87862368aa23b7957a36f918e4b28e8e37aa3be42da60e3058c0e96c52cb23692464928a3e3988e664b2a15a96ca60e0eb84da91b518f92a89d220d8d7a36b8d9642d8b969838e1220a917e460918e856a1c22f08f9205fa97a9b350b72368786279a64e87350af55a824a20da3763c1955ea7d936e03d872683888e2942956516dc24a274a4aa55a8a564db9d6e55c87ca55789e616d957a3b78e5e2a88e862368d7a5598816063a4e636d8e1a871918116dc24a36f85b65598c7e063a71243290c63f591b20ca8a223a645b736f824a1f2955e2798a561e188da9b091ae42ba97616d8d7a3a38c3642d8a1e20f87221fea0261ff63bf2d08b2e1fe45b72748e1a46091922f085b624aa3be0aa69773948a3e9268c7296c66c327490aa3ed8e1e0aa8b96039a1cd75bd56a20da3763c1955ea7d872675b88e283852cb491924a28fa3a2332a5b14b1ce5e57c92c64b2a3d13bcca561c98ef1473ce5e47391d28f493951f2c7261f2669b1c99db62a5a0e1998c60e0928dc619ba61f410a3f741886c58e9cdf21a58ed1871d056865c16a857cc4a212614f05f8c7285750b705a852642d817e0caa1c60754ef32eaaa0532acef232a88e29a6a1962a84e1737c8ec116ec9d203d8baa0aa85ba3855d6f092936e557956603d818e1dfa3a55f8cbf235355531159e3d3cecf3a3e9820d4a2cdc61818e194a0cb2e2fe516b45a9409410c60e42a8fb6410a38a84e97e22e285be1718d6207aaa3d45aea3a75baa22183824a8c09552853916a574851e05a8c4a9b0516ba88860e09289d229995024a292825748dc614890121b182ea416906287090aa3ed83368bb97e22e280a645aa3f52afe1b602a8abd853d28e4a1aa35554c60e09289d2a89955254095da310a662987a14e45f8fb207a85c63868e1e2e28d62a8f65378f2a3cd75bea3a8c0860e0c98836a5d8e5e1a5a53637c8ed2333837e23f862275b6977183824aa8995da36f91a6310851a45f8fb218883caa5d6a3f154a1f286d6a3b8c0956da8dce5e8f4ceda8f4a2818f3ce5e3b6a3c68f38e85a8ccdae365a285a8bcf423ff4c43870a2623106a2b0bd8a49a89d56e19d95d9a88c66e5406a1f291831da86cb861106a172b88af637ea931a84cad22b88bf98cacb762fe63038caa301a83c80634987fda82c8ca34588bda7eca1a2106303a7ea301a81c526a4f692b1f887dea4a44471da876632480862cd8445a7ec532a7e6a033418ec1a7fc72650169fb190a9f1289c96a28969f79f68765a7cc3763c387058c0c6428c069eb2cfa1f9a58cc4a33e690f022a2c18c0c5328c09409998e61e19e85bd8c0e7c6a7aa962998867e1a9832614f93824a392868c08cd620d86f60f29efe312816aa749b227f18906a43811a9c5a2c214069d30f285e639fa9d215ba95a2d1a54614169d3a12859a2cb830e31b8c1a9ba69638c0824a9b4a9d2a75a961a74e5e2a7a86a60c9853e4e088367bf816aa74981e6089b0a39f8e760c3a4aea7bc3aa16660270398b9680969eb8c087063b8a9ea93ea661a7ac6f219a824a9b4867ea58d5da5408fca8538202a58651b0c88316166808e9465efb7be845a804598f0a5998d9e4e79216369e7024831d96ec94a8cc94d696e69e3252a3320c894d69494ad72b58af231b641f08fa41da77c2f611469db0c28a499bfcc4a149816a6c8630308fa3012b3cace9bf484f3068451211c846280884da75d5da19e95018c0c6428c069d3312852680c9d721bb9f798c0c8368c0631f8c7a2ed903c7de90369cf190a9cb14c86f1a71d0863f983a5) (ReplayFast.packedGroup 6 0x55e664f11b9d0d974cd7a4a25a1f0178b1e0e9528368792828518e8124dc886026c09a24d611384480b9970c79a038658f3b78e8594dc97622f651b34e9d95942d0ea40064e709b86a124fc93e90ba2a5936e5c241a51ab36f91a9934cdea927e1423a3648fa7f93fd91bc9c2416906a898a29e6ff63fb3f783a58fcc4da8e963eb19da8a18f3e7de33d636b02e942d8d9cbf23c863371aa86b274c6333090a3318c0c3d6a4462b71ab9d79893e7da446624736c8e8d87ce3a61488c72a4b61a31199d25867c23e36ca9e29f3614f1348ed182ed0ca3f58329809c22aa025fb727f80d68915243188924175bc0be0135c9301783a56ffe6d69205b3f963887d67ec11208c82c9589c86e969501319b825e4044553154a1f20ef4b9f2e7a411583cfb22e255b3080a6a1552c52a1b0551f23b8aa54bfc62667e52fb1a5a9a94bcdaaa20c4fd33f4832d4bbe2868e952430f28df21a585f548fc9c219d8dbe092a24e5dc90ee47882dd47dc74e64651f32608a49464c8d2a38a429411c8d22a945bf371825e16f90468a799ba47c517f4a2917e464a1c28a791f384d91e32828a85476c9c29aa51978da9195456c95693450d7333a3a542cc18e9c4503f1df91dd058c67a53b40bb02e81620dc822a20d8316a42832108ecedea0640bb05880ba35ea30e08e95c1325cc363a3423b058aa3a325823a02e903e17f860642c87263838d7a20d822a3978e861668eda3248906836a05610586b67ec50b3a3f951d40fc0ba295816235e823a4e0aa3a42caa225408dc6097958a1c9903e435515708a90b7193859142cc0ba058823a325883642c872635e869608a86268d9859a2418c9280650b335e88364bc92ee08a8626397a3d216689063249c9140fc25e19b903e411903a41599ba416a3ea0cd86c628781c621040bb08e8c964e0aa3a058828a20d90b6371860619b80ba45589ca6a28e1a14a917e42ca1c28fa82e26ff51578ab960d02ec66e1818dc626d8a568ad80b942dc16245591da455823a547923e4908c96295872642d8baaa8d9549455cc96a3f816108ec23aa8e91f247d50cf26d8a5624a423b47c8c964e0aa3a0588836a88823a4338dc635e851e09786c6416903a435c22a193a93616f50cf35e924248f811e08aa1321938e5e8f3a1763a385920988ace158423b08e9382147aa3942cd2fe4beaa36589423b058828a4e0aa3a1e891f2a88950202e825e3718c966a286c6404894e41682e24a1928e57091de870903a047823a08b95b20cd85c616f8786333a8f205f83b215090b102ec25e3718a6626d8a56386917e460a1c240e8bc202e833542ce91ea48804d428e3a637a859a3a38b468a14ef3397a3a5325d5da325aa3a47d9382a8e9b3e325dd6e058883609b8ef217f90a2570938242c8ef220d816275b826e17f90a23258e0e35eaa3a295872608a859a324851ea8195d214d9fbe7ed8d3a7ec50b375b9589428c22e4564c978c0aa2675b9382325958a5708dbe295872624a90ce43590b2870a262a5090a20708e9e1f08a22258832d3bcdd6e0588ef235ea30e189958a5709382a8e91e275b816235ea30e20d872614795d214d84467dc4ef336f9d6e058883656289ca386915646095c22f08ef142cd0ce435a26242ca9fa3a75bff646a29a08ba9e567adb2a67a81c26ff5d6fa8e91f247d95da4e0aa3a6cfc51e469825e54051f7181950147ce99e05851eb37da3d5477c18e2059d6d476e2ae54e516b14d844102ec5c616f818e02e515b278a29a45682d5455c9e208ba29a45685b5430cb421d950b72729b3d2d2c6a276a45b709ba991058e30245a85b6867a33692a81622d290c292990b618193d942de0263b78e5e50193da26d90b63a150c3397a37647d91f28f44b4b058a33616d8b4a430860692993d9430e0262728ede397a4a65038baa45586c619b93d942dcdc619b8d7a6a24b4b16da33605889ca3b78e5e2d28dc6181866e3a18d7a1479a893cecdae3658afd2d2e4a639791da477a3d1058e4aa8cd85b605890b647a86065058676809940e36f88364fe94063ce93da43089b62368b4a45f915233d8e1233e8c7235e8c3694ba5b1809c52a50351eb5058676503852a1b1905a417a262415a4822818a1a86550c336f93fa8538f3942dc5b6058a3764fe4b4b1e188da27985fe29a8b9638390b62d28dae9ec8a36a59a0b9058e4aa8cd85b605894065038a561c990c1478c52a2eaa1a1058e4aa16da026505940647a91e25008dbe05860273c188e21e888365018726a7da0e168ac9ca295872624a8e0e1ef50c314a8baaa4f50bf1ad85367ef4f3b503a02650041673c188e2927416329589b62428816299877e1c99a2a42f90c24158bc225a88429ab825609681660588f398cdc5b64fd632f1498cf92d2c78623689e642d87fa2d2a3be3a3619f8c0a19e45a62333ca8f75873cd7a384614f36fa262a50a14e3a9619f16d931d80cc9e62368aa1809c18ea40602314786c575be48e0cd5b3f24a90d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3ed861e1d6859a1e0e95a18786f60f28506a748c723a38e52926938d1d6c24a27085c3080829e039875902de9b61d740af9f1836e02b80b64f68193995941502dc0ae17085320dba7c62708a8e43b80b636c9406293867e35e90f22f0892a1c8912e0808dae4418f9a43d90aa870861e1bd8e7e973831e056852607780e619f8d7a1878dfea4d862e259a55902dc9c22a390fa8d891063e6836e02d940614c867e06485269908e8e1e08c3631682f633c845231ca645064c9c22a390fa8d891063e6867e0c3861e0f285e615ba84a2e5867e149a6ea33da64231c8191170c36e4c740af9f189c202b85c284590f642a909e84ea2daa48a96219094f291e853284590ee43d90aa84ea95219a89c2427a2da43ea3624418f9a3ed90f22f0a02a2428a4e44b892a08287226089f7da54cc425435f7f1499fe2a5486ea07782967df6963080823e44ba029a48e7c602ba92217069531c8a1c20928836299815a0c782e2973832a30d818e06281c233e82aa2e68ba23828742437907a42458231bd820239c8e7e973831e056852607782966079822a54692314c89c29f1824a84590ee87090f63eda92298c867e36b861e4418f9a37fa935a54df76a4fc85a29269370f285e615ca84a10c80e697d817e14485022db8c26334a1622fe692384590fa8d891063e690f63ed90ee87089c298c9c8998de6363a15c8b187867e0f285321499f9e7df9c8a0a5a97a077817e1288512a03cc7233c663319f861e09282020a780e6a5c45c3a0385c24df8e0336c80b5170c24a2708a4e84a90ee43c90f6870a2621d78bc242a866a24a89321c88202170a67e39f8e02973ca420c18885380c7120c7817605c938e2708dbe38491ca4718b962ea804e18b810e4dc45c31c4861e164839e1708e522918e66380831d170ce863a387821bb8c5a0b882f6973832902be7c635e80aea03a11643d909e3ed85c208f9d66a5f94f29959595170e7c635e80aea03a11643ea36243d8fb643ba1c2270a922291852698c85c219a86de1b58c427e0a92f182950d98cc5fe1b886ea8488e9298c9fcd170e7c6170a02b53fa65657345c3270a7c635ea80e84590ee87090f63ed90fa8d8a922291852680aa7c6a038a3e291890a3988e663948a2a28da1164418f9a43ba2620928a661bd8e766b285920c78562056817207881d6077845205f818e06080f6140850e1708c722e1a49a861a162549692335e824a3a18e8e1ba86ee30d852633e8e0e0aa981e6089f7621588722929b0a0b8a951a03c9c2a6da1821d7cc424e340af35e80ae02dc23e252875e8a9897e25e861e164839e02d85f61b7a2fa7bece9229188760c740b71c580b60f6a3a102dc7160f6a4d102bc67e02b80b62918e6684590f63ed90fa8d891063e68526a03831e0568172075845205f85327be680f1878d7a09289c2080a1220a78e0e0398cfa30d8e921bb875980ac6ee3a48c3633e8e0e848a02a98cc20298c66433998a4628f861e1bd8e766b2831e0568172075a5cf114817e7bec3ca1405acb080830e973a4415dbc99a03840b702ba11643ea3621878d7a3a18e8e1bb8c361498cfa33c8e0e31c9f767db819221c9ec211c9b0902be7c64df80b63948a46399867e02b4e07080830e990892d02be12a43d8fb643ba2621c4861e35e883602b8202164831e0e78e0305d817211485324e3a49a31f91ca4de8c7201381b614340af360890a09289c2299a1220a7a442381806243787aa02ba80e1d040b735e8e861b780b51e0ce8e3168c6a37a871218785920c7839e05d81720fa976e244a21d02dc61e35ea7c63a186ee4df8d7a3a38c5a2708a8e43ea36243d8fb643b8dea16780b631c819214183960f991ca85041933a38c5a0e68452011814a93483e614440b72428c36870824a20d8a66a488cf233a82e20bd83062ea8b9a3808e0e0ca8452437a1220aa80b67be820a03f8f5a3d78f321e08f723ea888e064816e3348b866b2692330d8cea383a12208089260c78872595a019a42d07a4486903383a4659bfc18ea2866739fb83aa8b0a6fd919c526a585f7345e85267dc5547190a6713d2cf5617d47130879545170d0f63ed90aa43b903a270a692371a38a182a4664378b9a17080ea03b87123d268e3287a195a2cc61e90762db03da2d9a28e55225888a19f3e97a0a765eb2e5a5e99ecc81e233a5b199fc67e99f41db03d81d9328cc6620788d68548ca2897a7da8e867773f3a1c243190ee9dd889924dca3e22088ea2918a3e24d831d958ca522a190ee87082ae205818e958677b1d3a74e0c3887d9c4c32a9548a0a0ab90ee843670b3f3a1c243190ee9de561f36c823e8be8e92291a5b954ad52a995961d8b9cbaaa2c59fb19399f968fc98a09aa2e5545c3b231c8509544cdb6259895e371832e544866a3b48c723339a3e54552bb39792be4aea3d1915ce7621e88821c8809224b8772080a455873e1ce3a166cf3978eda89766c32d091194b3ce5e4b492ce8f466af4c095ed9a8c162) (ReplayFast.packedGroup 6 0x43b8a6616f90ae189822a02b817205da2ae42c916b49292464be957942cd56a2938dbe89887a21898712270924a49195720138c660f890b235e8e8e3a48e5228f8e669158d169208452351866a14150b342a8e122e5810645a49e342790aa278a5ad40ec39e9014a6742b85be02b822aa66955d24acdfe3a58dbe3c8a1cd171c81e23045bf24a8a66154c9c245f860619b85be3588a8e181866e371825e43b90f6870903a42aa1360cd85c638782e602c8b621544a6724a90b202b89c242b8a8e55ca2ae08aa656371825e2708a6643b90f643e90aa8d8936e492924655e956a193890a437877a39793062e58baa55789f6047a176201880a09a875221ba1dd4c1ce1235e922b3a38c368cb50b727da13d42bc0ae29e83260df4ba318393d924ac32629e80ae0df90ae4d4a2ae0a290b220d80ae2708dfe29e851e5418a8e43b90f244190fa8708bc241ba36242d82e229182f60c1922a4c18e8e30d8c6a3168cf233e8c722e88baa54386c653f832e3838a4e44b825624a807254ac74208395273e99081543c66a9f08ed14c1ca4627090b214795062a390fa8d88dae4c1a5ce30d8c5a39f8cf231ca7c23b0530735e89c22a390f22f0872253f9237293892948ac3263c8a3ea1a88e8a1b09b7a31684721149f2d42dc9c21478a8e4418f9a174822a0c7815a48a8e5e075817e06392363a3a21e42d923b246891615852373978d9636b922648b94fa8a191f320791f2232522b2708dfe29e83263c8a3ea1a88a8e82f90ee21ca2623a29223394a4825435157a3382d544fc3cea4750b302b89c229e832642c913e181866e45f85be35e8542455837d44fd0b202b8a7a0c9837e8aba6ce54393529b3a3ea31989c253fa12a43b913e8988d7a9208e523a3513f43b913e062a941476c10685d513f36f8cd643b90f243da1c2898a9422f090aa9208ea605f818e0608e122888a063968c722d78c8e0cb913e0958b8e54c923648e892a24c80723cb50b342b80ae995a6ce55e50af02b94ed2e6c77a90da56d064c11e85d40af2e680ae064a6560db93d9424d1b614fe29e2a340af064a65629e836e1a9832602b8cd614f90923c2a67e53d509302ba66606480ae3c28c663a4909235ea65636f922e489935253f8ca2293a12a53e90ee441818e8708f9a44ba97a476509336c8e9130ecbf21fe4b8f207a651064c36e064a7c6505475f29ba349064ca7a0db86a60c980ae335853e9f195aa2e680ae3c28c663a4a25e24d8e6605c84520c38d7a064a7c62708b8e2a390ee43d910687082ae42a8f9a84e875d2e6e66602b4b8f3198a7f23aa0f91e0d8d2805475f092952603da4ea97da44654d45c3063a5f5064e7c64e340af06480ae0db940d064ca7a0db86a60c980ae14fa7c6064952aa5a930627093b6555a69218296162e3963284a90f642aa13a8e28d7a551419329e836e1a9832602b853e06485c238095a1170cdbe0928a7a1a9832614f89c218795a24a79296571867e84a90f642a8fb60f2853217985c2156878216683aa1d7478335e85725e9475f1c4859a97f83ae00b87b20fa8df6399a4d11d6c81e233a77909ec0f68ac41939f180ae578411b063a55502dc87221988b902be7c60db80b606493da02b875a1c4836e9f180ae02d931e2708a8e43c8bc243b82ae47b9406293827a24a941647993fe92393fa046940231f90b1046c67e18785320f285e6046855a1e0427b0db80b602b89c22a390ee501867e1c4861e4c790fa8d890f22f082ae87091ee14c8a7e47993fe0f28b9a179827a15693fa1d7811a05fa55606a940129fc36e9f180b6505478306a875f0f28502144a672309a60ea1240b702b864210c853202d443336ca41d02de7c602da11643ba1c209290f610c91063e6909e42a90f22f080ae2708a6680a890a293875e84ea2da44b892a08282061c38a7e36f90de9aa8e1253d92221e04a7f84590f642aa13a543475f84590ee870a02a35f8a4e242824a43d8fb643ea36243c8bc2415a2622708a6629f8dbe99590de53d922a488864242b8b9a848829e09e8e0e03a875d2e6cd7a0808926166a9027dc4a7f845a02a43ea3622e6864229f4b9b84590f63ed89c2a4ba12129fcd7a08089261669f721828e0e919952d1d6cdb2a2c443314ca7c602da11643b90f63ed89c2870875a98c90aa19f90fa8d891063e684311e0e97a2e690ae062a35110cc61e0928dfe0f29c8a1798d9636b85720e7a84a10c8b960398e1297d8db605f85f614085122678c262db8cd22bfa1461c787f622f475b1d686ee99f475b02ba11619f824a43d8fb643ea3622708a7a1d641ab06a8a7d1d7c75e33d8cfa31e8c3a424475f07281ce0ca8a1e288884a337a4991d6cd7a18783ca170859aa568506140852631ca71633d8e0e7dd40b702ba7c64dda1121d680b643b475b18780ae9f189c22a390ee43da2621d790aa3ed866a60885320f2875a179938e36f8e122e5a84a15c8781608c5329f180ae35e89c22a390ee898875e19a90f6)) (q (ReplayFast.packedGroup 6 0x29389c248d892e1f087be360805a2e7482f433a55e20f481319d95a9045c10a00589c28fa88462948a8643b8552898922202b8016042811621289f621189c22948a86154935243ba1c208a83261a8a3ea1748dfe29e882e3c88e8a3a1a0be6368c3636588fe1e188120c782e2290832e0cc824605fa3c22328b9b2df8df9204c22a0568306204482f8fa89c22118a522a1855243ba1c208a882e0c782e22908332869817e91f94f920be2ae425882d212e3ea270a2ae2118a522a1855243ba26253f83261a88dfe29e94f21c990d235e92223a18e8e3c890c234ba0a5211c55253d41178fa89c215481162948a8643ba9524f6481327d89c22948a8643c90562128812292898a193a99520bc64e0478bf233d411754b923e4f8410b02b8016270810a42b822a8ab956220b8df209b8626a468116a668a7a2708a522a190f22f08dfe2418b9a1c592d2a8492be4b088452e6ce5e4288e5ea8ca3a5045c62637c826ea46a2ae39781168f489f6612482f27080ae005810a42b822a5588a522a190f642a90f22f090ee0aba1c28ab8e5e492956a20b831e0b882f60bc95122e68cc63fd8d7a193903a193811e166a1760eaa2653fdc9c229e923638487223fd4cc729ea6ae2708a5255a955e2418726434a2ea35e85fe3a3859a30d90c2a56a2e6815845a7cc4b9b29082e2335811642e91ce95892c520bc0ae270801604290ae08a95622948a8643ba1c249290f642a82ae8ab8e5e1748a7a0568306425882e2e6a6ae33195123fd8e1e38485fe35e859a1648e8e0238ace92b891a1584ff727d8b96047a54d331c9c22948a8643c9056287a15d2e6ce5e3b6a3d23a28042009a6b920bca522a1956a43c905639785d229e8116557890633141172948e5e3b692ce4ae93f23a1410b02b85d200589c237f8a7a42b822a5588a522a191063e6924649291c21c4826e189811628d8a3ea87815a20b89f685d80e601e810a013813647aa3a236b8b9a1668b463a48f2291f95652e6e5f24db4847433a01a383a0d920bc15a8ab956229491c218989c22a1956a43d909e43c905637f8a7a557a5a6434872690f8d7a21188421668c36287808e3a48f2220b88f63438b9aa824d0f023a51d20bcdfe29e8f221c98a5227090d22a190ee492924643d909e43c8bc2870a01a68a8e0e258a0da0ca9566343817e20b41178ab956229491c2189826e2708a86492924643c905608a8ff6424a1760428116877509355a8a522708dfe424955d3fde2ae5588a5247089c22a190f2415822aa668ff5470d57a99594ed425c0929124ff755a89c237f955e9698ff5424d0d23fd8d7a4308e8d3fdca5229e90d21c98d7a3a18e8e3c88c3634c8d2e2119fb2122a055370c96e262a12d33dc9f69cc82d5331c72621098e28d1492b209815516fe4d23658dc1005c92a16f801602b8a7a0c9837e1898df209ba91a39786968e98cba3338cf63fd8cc629083061568dc21c5984a21f89f62404dc32bf8dae9344cf71898df209ba91a08a8a720c7817205d92fa2e9c9126904b8f11c9ee124ae6ce005c01654d90ae24a85be02b8dfe29e8b8e3c8938e189822a5738a4e84a90f642a8ba633d8d7a3a48c36578954614aa2e533dc9c284a90f22f08a4e24c923601c870e43ea36243d90aa43ba1c257892b214a95462eaa2e61cc8e1233d89663708dba30098320cd90960ba82e60628f412e9c9c219a95e286e8ba635ea6363a44ba709b95462ea83ca3848db617d4b8f005938e31985be42b892a189822a0059536573a12a4418f9a4248d7a3a3859a291831e05d8b8e2e95093270892a00590ae08a953631995ce84a90f22f091063e692361c88ba7973a1520c795be056818e2b0c51e075401754d90ae24a85be02b8ac237f8a7a3c8867636f89c208a801635e90923a1401720d89c22a3867636f89c243b90f243da1c2898a9422f090aa9208ea63848a223958e5a2d7832e096825654a8baa2e995c64e192924a68d5e44b923606080720054ac324a953642b85be319867636f89c22b08d7a3a3909339490923a74b8f2d4a99a1dc4ac308a89c22a3867636f828a20d89c243b90f243da1c2898a9422f090aa9208ea605f8e122888e563968c722e38b5e0cb825654a8ba6555912e48d870e01c820e3e78ac249a818e47055574df818e56b552b0a2955644b923601c8b0e54a5557a669585551e99a56555378ab90ad54cd8a611997f9543c886222881e24053078249f1a1189f9d45acd2ea80463709b86365e250b304185b5299cc668dc49e331988ea21e492b2708a8e43ea36243d90aa43b82ae8708a6642b822a02b89c229e90b23358baa278936e0c782e2291892a4c1957a36d89660cba4ea19aa5fa55949e327090ae08a8a6643d90b22ea89e242a85be18980ae05c817645a8baa33589c237f8a7a3a58dbe55a8f223848a4e35e936e1498e9245fcc368b950b343c8bc242b822a02b89c242c95728ab8c6655a831e9738a461c88e8e35e923542cd0f22f090f6) (ReplayFast.packedGroup 6 0x425c2ae870a6fd3b3e3ea9a84e0730c80f229e8326989837d380cfce9c290c625388a1355ca8a2a38a024334ca38c6a28130ccc32204836e005957656e818e328832e43ba12a57291f65648a820628a0a0cc4ca3397818e19b950a37ca3a631c90c242e90ca0ab8a0a3f590ee0ca89562a34c33204836e00595e655d95ba2f9c67624dc32e43b9095204ca7a0c9881120bca7a0c9828a204c37e9f180f11d6c10e95e472f8fa94a5197c9ae48d463340ea5fd170c41e46845bb3768eee4d742df94e8ecd081c792232418b26f818e42b4183a878e85046c82230c40f306080f20c98a7a0df820627c811a505824a271a11643b90f2441a1c22f08f9a06295ce29385ba56f881e85887862338e0605f82de97d45bb43b832e19a865e14c8f021bd418b43d8fb643b82ae87089c609289f21d6874e9d395be080a4ee0a7877a0398bf6201411b0c98a7a0df85ba062940650389ae293a12a90090ee4f6a1c20ab86320469402204867e858a7b213e8bf68b3a23d062c9c60c98a7a0df8a8e062a16205f88ce1e189c627c872e0b7c0e620b418b0b789c62a390ee0628de227ca80516ec74ea00420706085ba43ea36203c832629e837e3c0864aa1c8da230d8c5a3a18e3e3988b968cb929e4a58bd5062c2ae870950604694f9060c18243ba12a03c832629e837e0628be689a95ce50182de53f418b1708205060c0f20608bea0c98a7a0df8f1614e8d55060ce020c98a7a0df80f23c5818220788d6081992e06291e6328420784aa7fe561418b271824a3c5893603d827a1cb85fe05f88be2fb89769314183081818a8c48f16060a63e53e4e0325080f12f9c9de3c588ea2fa874e1fe899a1978e4924dd5968c4893529fc63297849373c5a63a53c45c33c58c663678e9116ee7fe2a389c64fe42070aba1c2505959616e95bd062e3123c593da50086320cb866a8d3418309282ae870832e93a866a99294f103cca7a38080f243ba12a9b28a8d03cc0160c98a7a0df86a638085c203c82ae87094124a992ae45d95ca47a91ce09289c629390f24418a6e207a1629ec88ce2f08f9a05f8e0697d832a32f8cca03982e218b8be6983891693740f35648a7a50e8a8e43d8fb650495e64a892aa572917e470824a09e82de03c82061cb81820628f2e4138615170e1c20c98a7a0dfa72e3198f0a3998e9224d81721148a7e00595929ff91063e685c147ae11650451cf57995de04695b9380c0160c98a7a0df8e0245d45c30c98a7a0dfa72e3198f0a3a489360c3801650492a64ab917e0928ca217095b9470d41245f824a271829d45fd59203d941145dd41254282de579515719d8c7e3fd51333328cbe67ca49d082c25e082509706390962a38a0a280894e0cca4e2a6e50cf25590cd08bc22e8db50d32828a89433c18e82e889d430c18e64990bb06390962a2866a43b8ed287082ae31ca8a142bc77e9dd50a319d8a8e2a28956254a695256c3320cd8a2225650972a2832e43b488b34e8d22222509333288c9297c18e26f8a821df90ee9dd82ae297506f2fb8e493fde1c28988ea23a98a228df4e5b19d905a41a9132898a29e9b58959362c792a3c4cc71249aa12f7c3d21104b9f8af829d212c71e1c58885211da620739bf9210cea6257a7611cdcfb23eda1c243d873520bcbf6202481385884da9ec473f207a6a51cee29e66e87378438a0a86642df271824a19e8dce900977228282dd1cccb22018a411082cdce0b740f303c820a0a7472f09291063e690f63ed90ee870a7ce0aa472b2f78e3d0cbc2ae870818e0cd8332258a425095c24a0cd411726785f5042c2360c74017045810a02b801629e83260df822a095a99a0cb419319381910cbc25627d822a39789c22118a522a190ee43c9106154a1c2415906e48b9352489a3d2541852a1ca86c617f811e0b58246a38832d1cac9c22948a8643b82ae8708552397866a27d822a193811e84c82d63b4824631c8cce95494f9095c2568ab8552a3f8a5239789c253f94f248b935248990d28f48d7a5418e8e14a917d095e8fe2114117042801604590ae08aa99a8ab828a1cc8256573872a2708a522a191063e6906e43c9056565938e1c9816a147a11e0758a1e9fe87351cac9c22948a864418f9a189826e19a938e0f285f625e816a1479155095c9c22948a8643d909e42a90f22f0905643ba2628708dbe19da9429208ea62888a1a3958e5a0cb896209682561caa1c219da2629208a220cb82560968e5a3958e522868dbe3a9a94220b870e1c9873e1ce937249381823c9a4120f28f9e2d98c7a2d7820e7169c622e7958d1caca52270937e561927a49d8182204872e1ca8f4290491762d78d8a38448131f081c22104733204873256a473784a90f642790f22f089c248d87c21ef81caa53473336f959a293a12a43b90f243d9376498925e55fa1c2898a9422f0909e9208ea606281822888e5639683ca0cba7fa095884a1cd87323c9a4123e78b6631e8b5e0839c5a71895a22e7cd3a717484b))) (q (ReplayFast.packedGroup 4 0xcd833225889662878a22229a3063aa4cc343b90ad32dc376881495b0d8a125204c7ba1d044ff19d895903cc4fe03c836e9ffa12a55791f655a465f3978ed6333a57118dc1b61cf44ff2048ece27e836e43ea36230c924a49184fe18d95723768e5e3b5a57231c8cb6330852667c8ced18dcdda3b9a59113fc8120db957a3b389fa43ea3624418f9a43c8bc243b8c328c494ee09b8de218f863613f865e8a544ff858a7b213e84fe17d465f0db822e55a9572491924a27e865e39190a23988e662f550a32e59229197c9fa2078a6e29e8d7a3648e7239f865e44c9aca1c882d6543a5ce039815a93291f118dc63e37889fa2fb863614da61a15c8e453b3c8120db801655d4e078aa92ed30cd0b23818c323b3a12a08b95ad3b3d0b2381836e5598c323b390fa8d88e5e3b5a57231c90a256d852a8e18cf142cc93630c8ece19aa3593b3ce063b390b284a95ae47da7fe56050b34418f9a43b8e060db8ece30c89fa55995be49c926e8c494fa18f90a256d852a08a826e0b590b203981125ee50a349b927224ec9fa24e495b898a1c22564ecf381836e30c822e3b3a12a57390a255a4ecf43b832e19a8c32381836e3b3826e378863e90250af0cd833225591e1) (ReplayFast.packedGroup 1 0x89f228889e257a4b5229d0f636f825219c90410cdd09643b90d23554333))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,54595592),(5,21640823327),(38,32935873173),(43,13284499833375),(45,8390194910039181),(46,16265550367),(55,14321487269511),(60,4582881094558301713),(66,40441989),(69,8669056259419814),(70,8812479994763946),(88,6767923448282655),(89,32405564111),(96,34423777420),(98,10104591201091089),(100,27017948308),(105,14246448278667),(106,7296518382493316),(118,9575172178977294),(123,1792762621751402502788),(127,12252775786643),(129,16386294125710),(130,4476807367376410),(139,65383065),(142,66962073),(144,7507624615810182),(149,19662099984910),(156,6836922120737924),(157,24602290323),(158,1750497904208129041),(166,19248976242696),(171,211791),(178,12665898739848),(179,13696690890888),(180,14524547674772),(183,4620674416381623438),(190,1792762621681473227908),(191,16313948932740),(202,19657937923086),(203,28391763361297),(204,5156593958729039374),(205,7572182285841),(207,27960610824),(209,11016497343630),(210,13078217176214),(211,13078217176206),(212,13284375604366),(213,13078081645710),(224,61429389),(233,39217809924),(237,39474187782),(238,42024324645),(239,39486770694),(240,20217230544390),(241,16524545479372),(250,300148345282963164646997562500),(268,55941304),(273,7473132551368880),(275,40024692234),(276,61429386),(319,28398206598670),(335,112509528),(337,41084806677),(338,41100536883),(339,21043474884114),(340,8328092872223),(344,32528492178),(364,201515),(365,14868009003144),(366,34290918081),(367,4511848603484516002),(368,8671391777107093),(369,16383207119502),(372,114368),(377,13081444705446),(378,8177645701632135),(395,31189200520),(396,4402739388914411654),(397,31998188167),(407,66974415),(416,50687647),(417,34288796343),(427,6697698744894013),(430,13268983380734000),(435,17618140230204),(447,17624583208096),(452,93843),(458,9024343216868024),(459,17479216169535),(460,145115121196138077561203200518),(461,19323208351257),(462,29493690908185),(463,16383072345223),(464,11406618723912196),(465,11406619797654020),(466,11406619798702596),(469,60140233),(470,27017157767),(471,17208109275802),(473,15696548434117),(474,14595962014340),(475,15695473642116),(476,15696547383940),(477,8142874722520726),(480,17623909749816),(487,1163827537165161588665478),(492,16930540973703),(498,33067462279),(500,4439755275993715350),(506,31328406153),(512,15970888681608),(515,20287294824976),(516,5840366358307803652),(523,7223873141223953),(524,16108059989642),(528,6893260553468812862),(529,3753197116420529161),(530,31729223308),(531,62215818),(546,9058976347293836),(549,22967089927238),(550,22962927864846),(551,13463399517691406),(552,22967089925134),(553,12428826978315801),(558,16383207118022),(559,14321487285390),(560,16383207117966),(561,16383207115918),(562,16383071587470),(586,7224499296082059),(587,11969020535539732),(588,11970670340647444),(589,6676408712721),(590,17143547118745),(591,7614489052653700),(592,127701),(593,16796599290004),(594,32805062804),(598,30248877718),(602,7588219999861902358),(632,16588961583812),(649,295536007888346133676176406),(663,1750639056296619025),(665,16588961319052),(671,17625656946352),(672,47270115401),(673,47270115416),(674,92324444),(675,92324440),(680,34418831568),(681,30255718560),(682,32405565600),(683,34418827424),(685,151305),(687,3699312110342660),(688,18700426288140),(691,32677944012),(693,32274487459),(722,4620636067547135038),(730,8386960924953739),(733,8213862748890262),(738,9859947972275208),(739,9019316715675661),(742,8953906156134070),(743,12426134022531080),(744,6414017338044982),(745,33612727962),(751,24755147166280),(752,213845),(757,8777570231616674),(759,15973971222664),(761,4475091664780817),(775,4530145099213014178),(780,7262089777528337),(782,8494305050463428),(784,14539889302847001),(804,27432946341),(805,65661037),(806,8531211577296034),(807,8989158978978978),(808,8988607743362210),(810,34288812751),(813,34418831553),(816,14515628106333710),(817,5779872394797604),(829,4186426006743361672),(835,27423743629),(854,16318115456154),(855,7335878509758284834),(859,80626663914430067313308788048082070),(861,17212950832818),(866,32004480651),(874,3418732770896904),(880,28360124552),(890,33618519735),(896,19737279241742),(897,4602202074095644322),(901,17626477223095),(904,12531010440324),(910,9024343484254936),(911,17625670340792),(915,28641167508),(918,11302923856282143),(934,26267917806702),(935,26267917806654),(936,26267917802558),(937,26267916753982),(944,17626477227246),(945,4620675243831819426),(946,17626477223102),(948,17557085609150),(956,66968759),(957,27425327757),(966,65389249),(969,7009925527627107332),(970,203559),(971,7081983121665035268),(972,199463),(973,204661),(974,16867739141282),(975,191301),(976,7298155903778819076),(977,2111702527254995972),(978,1163494918183321801921668),(979,22349563349076),(980,4124416848988676),(981,6838365632402564),(984,203529),(985,207625),(988,201485),(990,199439),(992,207631),(996,217873),(997,219921),(998,221969),(1000,201493),(1001,204565),(1002,39486778407),(1005,215833),(1006,7614145051562119),(1007,30254932128),(1008,199475),(1009,11300861594058266),(1010,56404766239),(1012,1173121463805031446),(1013,221983),(1015,201509),(1019,3429220652639612447),(1021,28398218411039),(1025,199467),(1026,4439367835572841607),(1028,2290839871045146),(1029,213805),(1034,4511953607518947994),(1035,2291984841444441622),(1036,203571),(1037,193377),(1038,48318100),(1039,1425851703751355409),(1040,3885223525966516335126),(1041,15490927663776),(1044,204601),(1045,213837),(1051,9024343485296824),(1052,219989),(1054,201541),(1055,203589),(1057,207685),(1058,208709),(1059,7083676930625537058),(1060,15902035250318),(1061,28395928567313),(1063,215881),(1066,215929),(1069,15969948371097),(1071,4620178930262112825),(1073,217935),(1077,34291162807),(1078,16796194261652),(1079,7444104811786046486),(1080,199535),(1081,208745),(1082,208751),(1087,17143547130018),(1088,14388854860429),(1090,201581),(1091,201589),(1092,7155734524663464994),(1093,8282786366043278),(1094,15696548432516),(1097,203625),(1099,15594727956),(1102,2236369828554684335266),(1103,13627029000327),(1105,4439367835568378503),(1107,4439367835577029255),(1109,14539888233579039),(1110,25854794035223),(1114,8989227832695505),(1115,203637),(1116,17280318675596),(1118,28507736741),(1121,4511953607520000666),(1122,25549696690),(1123,600858699331180672332310),(1124,16385488820896),(1125,25915982639152),(1126,15695473642133),(1127,4494186185598529672),(1129,2292090394021740054),(1130,2292129433137478712),(1142,7084723748284551),(1143,1425851497592925201),(1148,4511988791488361614),(1166,55405747),(1167,4476743348141593),(1168,66940566),(1184,4620675246528254664),(1186,13237654554444343),(1202,7085755747341444),(1212,2310066203854309004941),(1215,14868010840724),(1216,8459658733853248),(1217,8601228253128764),(1333,31869741716),(1347,4331774574818592908),(1349,12117482200615),(1351,16591649610400),(1353,166677),(1356,28374553637),(1359,81561),(1362,11266773109733393),(1364,17614213505579),(1388,14822876119068697),(1411,14504285088001032),(1415,67218124),(1417,14596633102989),(1427,114353),(1428,22280833894933),(1429,31865277069),(1430,191337),(1431,15283954463882),(1437,31733932196),(1439,31733926028),(1450,15349990889534),(1455,53549703),(1459,7857129171729937),(1471,29976777892),(1478,31733926048),(1483,32808217236),(1484,31733932192),(1487,114340),(1494,39620463108),(1497,2180830556965990666372),(1499,8701967509033095),(1500,8465531026969),(1510,24266304926734),(1528,8495820638884528),(1532,66974361),(1541,16792291459725),(1557,17140997254809),(1565,33476151444),(1566,34425106073),(1573,17143550808771),(1587,32400311948),(1589,33612727967),(1591,66946719),(1606,55937177),(1617,6907425749764101),(1624,65389209),(1627,5840788570236004868),(1633,6489413230045743153),(1635,4401152097280864789),(1642,27952957448),(1658,4617888244906876945),(1660,8777776389260450),(1662,42021509),(1671,39220169225),(1676,14868144796308),(1678,2292127782252592666),(1679,1182642709813306566711940),(1683,3176173414194881038),(1698,1118157802926763438128),(1706,17209720642187),(1740,16245760530482),(1743,3826384948061870212),(1772,34418823840),(1788,8315216172996622),(1791,6893893873236750398),(1828,39217809929),(1829,4620284498969406008),(1869,17556937978518),(1881,32805067465),(1883,3500503231390880388),(1906,4295746323652600430),(1948,8601227446249580),(1982,9024480646367892),(1983,30094442545),(2029,600790978725648272808025735),(2042,8315216172472381),(2046,16240656586812),(2056,21998972989457),(2057,50672268),(2060,34418826953),(2061,4620075866645389880),(2062,4402421487757457456),(2064,17691154349116),(2114,8390120394246725),(2115,47270115353),(2117,92324377),(2118,4295744674378867208),(2122,92324437),(2126,25854794034713),(2128,8530935485400226),(2129,8742592823282888),(2130,12885191691639851),(2131,8989227831878287),(2133,34418825929),(2134,15489718391438),(2136,27836912270),(2137,13769572678728),(2138,16383070510219),(2139,11687544348772364),(2140,13353362459780),(2141,7084723748284552),(2142,34426711278),(2143,16455554409626),(2144,108053080),(2145,2347068377903649103002),(2146,2272847610726866517004),(2147,21516594318),(2148,15489719176334),(2149,11688989202617361),(2151,55941280),(2152,17615045032485),(2154,34418819760),(2155,33611404939),(2156,2291727826956478139528),(2157,39487557129),(2159,8742248285573317),(2160,211743),(2161,14679660830168081),(2162,20217227660815),(2164,104107),(2165,1804118820294498826),(2166,55939732),(2167,6836920641457284),(2168,8177095005516424),(2169,32400315019),(2170,14937676148390),(2171,201523),(2172,6638287870832712257),(2173,62215821),(2174,16524543891627),(2175,27964280840),(2176,21043878323751),(2177,34418831520),(2178,28506688165),(2179,12674634408300583),(2180,4638442666026172607),(2181,4511425016630686861),(2182,8178677569393288),(2183,4511953607518925965),(2184,65389216),(2185,151333),(2186,6836921314907270),(2187,4476807771353143),(2188,151309),(2189,10351841726713381),(2190,17144231334584),(2191,33484280503),(2192,4638055086021505201),(2193,65657045),(2194,8811376984807051),(2195,17620693781124),(2196,42022041),(2197,108053077),(2198,26267917779511),(2200,211839),(2203,34289608370),(2204,181057),(2205,33468268697),(2206,31720020005),(2207,8773574548860052),(2209,8988677133927586),(2210,5047132827281795089),(2211,17626476176031),(2212,32140284620),(2213,34425122999),(2214,14664681468548),(2215,220001),(2216,32805857988),(2217,32805857940),(2219,109209),(2221,6697698744894014),(2222,8777913827689634),(2223,181017),(2224,27425315460),(2225,67233947),(2226,17624583205024),(2228,17624591610061),(2229,59076249),(2231,67234035),(2232,59076255),(2233,2183725488440119856),(2234,4265433113072184),(2235,13237654829437496),(2236,30255710880),(2237,50672264),(2238,67237077),(2239,5047132831443332113),(2240,7084654624051335),(2242,34423030473),(2243,64072345),(2244,55465242143),(2245,16868546303180),(2246,8989020060222626),(2247,13483945434059320),(2248,11770662554756),(2249,4620673869442284706),(2250,1173364702432691474763926),(2252,4403021346264126598),(2253,12116119813689),(2254,8459670569981640),(2255,110805),(2256,27555080325),(2261,28321164849200),(2262,66974398),(2263,17625670316183),(2264,217969),(2265,4638654321209217728),(2266,1885176131572788641304),(2267,65383060),(2269,63292105),(2270,5912387944550011462),(2272,32797451427),(2274,25854790888985),(2275,34425131161),(2276,66974449),(2277,8531211309384866),(2278,24265498044424),(2279,64084123),(2280,17279518606498),(2281,34291178679),(2282,17625670856888),(2283,16248049867459),(2284,13237654827074073),(2285,30252831392),(2286,4402949244878872597),(2287,8354461990884038),(2288,8670227180917398),(2289,67232485),(2290,8989021002106018),(2291,24273170780208),(2293,4439684908055106198),(2294,12597045308431),(2295,24603604110),(2296,6891571704803900954),(2297,49888921),(2299,20217633197574),(2300,17557069062799),(2301,28870920663088),(2302,52773800452),(2303,62740106),(2304,4475093415652895),(2307,16039743163012),(2309,34426707134),(2310,67168877),(2312,7984501533204),(2314,16383207119558),(2315,16863704746628),(2316,13764335571590),(2318,8777703231680648),(2320,13041436692),(2323,65389264),(2324,33483506384),(2326,539384709942891190977570),(2327,567737463705964634997794),(2328,22962927866382),(2330,14321217247371),(2331,22076029452862),(2332,9023997737010338),(2333,9059665564516544),(2334,109257),(2336,26267917808190),(2337,14045656717961),(2338,1551522592834063335436808),(2340,9892246799002638),(2341,27971127435),(2342,26267917808238),(2343,4512201275197457570),(2344,34426713271),(2345,66962103),(2346,115413),(2347,8811376985315972),(2348,26267916729371),(2350,16929735392918),(2351,9023789157423816),(2352,33067462294),(2355,13449173917819471),(2356,4512200447205404322),(2357,16314604524676),(2358,43109365848),(2359,2125490676725617083546),(2361,8950050327179927),(2363,6026877270826430993),(2364,13764333998724),(2365,34425131192),(2366,13287603134624),(2367,8177644761352201),(2368,16386434632887),(2369,17280317884556),(2370,188199),(2371,12597180839062),(2372,48054431),(2373,30253617824),(2374,16592721494076),(2375,27417975428),(2376,1588051654918547473),(2377,15695473642125),(2378,2254762350482360162346),(2379,64084171),(2380,16799952638660),(2381,14940098106510),(2383,4186389996666695812),(2384,33462235784),(2385,16524814698700),(2386,8989158978454690),(2387,2217796525469534095496),(2393,17131724417160),(2394,27961936012),(2395,13699912116360),(2396,17626477228782),(2397,66974446),(2399,6836922254167172),(2400,32811073684),(2401,6836922119429764),(2402,1792762621682012202116),(2403,34291181793),(2405,16864778488452),(2406,16864778488461),(2407,16245767616140),(2408,16998448837268),(2410,112509532),(2412,16383207118025),(2413,8706511870202504),(2414,8601301947593876),(2415,21515020424),(2416,8139017555611783),(2417,17551697196173),(2418,15348374513811),(2419,16245362606747),(2420,13246176440648247),(2421,4602202692574348450),(2422,17625670345400),(2423,166693),(2425,67207870),(2426,854655586344896292999687705),(2427,10068163423644689),(2428,9575582212036616),(2432,7226149638837894),(2433,4367909821669803170),(2434,17209049584794),(2435,8530729728574626),(2436,15973702787238),(2437,7085412149957769),(2439,572495875448765805507094),(2440,16999253881998),(2442,8848419876603042),(2443,15969947562632),(2451,11703814486053),(2454,8740414975519),(2455,28963814796825),(2456,4261783183310361),(2457,63275703),(2458,7893821484461105),(2459,9023791846235824),(2461,3500820990655270020),(2462,13764332950150),(2463,67207863),(2464,67229851),(2465,65880212),(2466,2292129226040586302),(2467,32400841412),(2468,4263984624316945),(2470,4619617440602823241),(2471,8738252460667415),(2472,8950049094532639),(2473,16383071558791),(2476,9857679029449236),(2477,2292127782259424311),(2478,16593240528004),(2479,17615852960293),(2480,16315023723140),(2481,14321487285439),(2482,8741145934869076),(2483,66970317),(2484,15421656855129),(2485,47276933720),(2486,16315023723157),(2487,1211152947880551622217904),(2488,8597104271353904),(2489,6414433838246534),(2490,23666968716),(2491,31721543205),(2492,31719973413),(2493,17556534023823),(2494,17626476174529),(2496,14250475077274),(2497,9023163679957577),(2499,17626474059454),(2500,1351613135203127036224014),(2501,8460703375923343),(2502,185097),(2503,529875341137305143610372),(2504,42024596),(2505,50675348),(2506,38545963033),(2508,15969947823752),(2509,17280318675652),(2510,2365785303046307806370),(2511,8495331539504270),(2512,42024588),(2513,8742248554809544),(2514,16314218419850),(2515,28642218644),(2516,2292129434753871928),(2517,16936996032198),(2518,16937400258246),(2519,8494305050463368),(2520,6893260553460681790),(2521,9859946764315668),(2522,4265089115931184),(2523,8174891946811016),(2524,47270113357),(2527,47276409436),(2528,50675340),(2529,34418829984),(2530,42021516),(2531,6836921314120841),(2532,16800081341604),(2533,5992634760854028),(2534,59081369),(2535,9023158443348540),(2536,17615018805773),(2537,34404386956),(2538,181009),(2539,8460565936970893),(2541,67239660),(2542,66967745),(2543,9023165033402429),(2545,130753),(2546,16245729547789),(2548,32808217284),(2549,34405959820),(2550,67226309),(2551,189281),(2552,8425382912039089),(2553,42018829),(2554,16524545464485),(2555,16524537583269),(2556,8777846450663608),(2557,8315628489308208),(2559,92324425),(2560,65383108),(2561,33484812481),(2562,25944205452),(2563,25320875153456),(2564,14389802781321),(2565,9058697573914277),(2566,67224217),(2567,14177456166025),(2568,185127),(2569,10387100467251272),(2570,2021314014958603782),(2571,15421668110873),(2572,14177456167561),(2573,32926676108),(2574,16245760021612),(2575,15350397234854),(2576,39487557126),(2577,39487557135),(2579,14177456167558),(2580,39489129990),(2581,32140284639),(2582,39474187791),(2583,3500680253165605508),(2584,39489129999),(2585,12674085459118152),(2586,12674015933009969),(2587,7859195335703613),(2588,65394881),(2589,29967847559),(2590,20217230544393),(2591,20217232912935),(2592,29976774816),(2593,39489129993),(2594,13215379258935),(2595,31729996960),(2596,34404384781),(2597,605607921918219961953244322),(2598,17692763441300),(2599,17615853013034),(2601,25579782195251),(2602,39354912271),(2603,24273170255920),(2605,16378902418055),(2606,41759380),(2607,1201699009626303625254030),(2608,30254925972),(2609,34425369253),(2610,3811544745261477166102),(2612,16524544690380),(2613,35593931268),(2614,142089),(2615,64073941),(2617,29976774796),(2618,52773017),(2619,12515685449232),(2620,31998184587),(2621,16524542583437),(2622,12668854413458),(2623,66940569),(2625,2292093695651249166),(2626,185157),(2627,27425319565),(2628,7083486392946823),(2629,65880204),(2630,16929735394966),(2633,2253678528049456635916),(2634,3826420063579500720),(2636,16934844335766),(2638,8315629300930608),(2639,4511425017169654925),(2641,31734421564),(2642,30245156912),(2645,189249),(2647,14664677542548),(2651,10068163423646225),(2656,4331844943832257678),(2657,2356399871101601152142),(2658,9021519234898505),(2659,8354667073706632),(2664,16864779537037),(2665,27425315465),(2667,15967660871815),(2668,4257882987718301721),(2669,17479191248400),(2671,15966583984263),(2672,15971962423431),(2673,43646994948),(2674,25953923232),(2675,50691232),(2677,8952248126176799),(2678,8811376984795789),(2679,61429403),(2682,16868546287787),(2683,32797436037),(2684,30249676976),(2685,17620693782725),(2691,4349823607406954632),(2692,17074703667395),(2693,4584398230452530326),(2694,8425038900453512),(2695,65874060),(2697,8952249468354079),(2698,17209720673419),(2699,5316572067735800836),(2700,17556412662946),(2701,34288796834)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34937,get4 s34937 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34937 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4399d0e1239d021059d1a383a20d384c1ea384602b2c59f7272f9d121e8856e7439d0612385a674084167468e0e2d89ce28fb5d137dc9cbe30da02a82d9d11459cf3245960b73249d1621b91b980ae0a67dc9cbe1059d1a0fb9ce62d8a02a65c80aa1039d0a01887ba82d9d22161857270e9d060a581ea82ec1023848f5982dc7ba2c18e0e4b38bba70e912215b910ea299d0580ae02a829dd021239d0d80adf721049cbd549d65201c8926549601b5d683bd7fecb6202ca8293f5c7e23f581212eccb6202c8bb17fad08a3da810146ed1ba6a39a8211d9a957ebdcbe73684767325fa729a8a723c85f7f135a179529cb261ee94a63f88fea3cd90e63618aba2ee526b49a9f73126a64d7becd2a0f149672599121769cb622ec52637229262258841265c847265e52634989c89749cb62a1e5c8b7229cbe1259d0d722c47211a9cc96ffcbba9c68101498c15a4989bfe74885860c85bff498815a6ff9d0a15e83216ffc962722926245e9d121059d1a2c387ba0568e0e0c8856e0fb9d067499ce5498d1ba722917a11c9bfe4989d7d6ffce7e765526311c8962105a7e66ff9d92761856e15e83ee2c887ba755926273b9d271698b62a1e9ce3a088bb9724cf3286d5c8b71891ba39fa891718c23e4365bff15e84164989bfe3839d2211c9d916ffdd1a11c9d85498dd0a11c9d6146ed1ba747847276251bb1289261258c96246e973a122978b1179d0d5ceda8e1169a8146ec9627409a8611c9d31258d1ba5ce978a1168961549d526085573b46e9d0272f847e743572331b8e666aa51bb46e808e05e91b25c797226aa8e7674951bb023817a46c91ba116972a5c99aaa39d9d5146ed7365ce9aaa39d9d9546cd0c646c9d1e1169d8946cc48e1189d0d431dd02751847674c4f4724980723d1504337190410bee5860be4ff719d8ff53f5e29a1da4fc70dc8fc5227cfd646e8fce431818e31f889d286c9c2286a4620ab90c643b91b26ff4a1b2708dbe2868a029a25c5f29da512a855c5b607981a16997ad6b2c66e55c4deb3988de9587cdb208f894a8be9efa587424f029824e0a742df9c382dd6adc1220015a9f234887d649cbf66495a9b3c38aad698c9ea881429392282020a6829e3838291692e33a2325a430758a8968fe54a95d5a2b03d81dd673cda23a48e864a6a62a38f59bb3688e5e3b58e85651c3fa1424c23092860e4694833308883164bcfb68fd592727c8809635c39e0e585e5204cb0e20458d30d6a18d2ecc3bea088bb1612da4a84187ba83b583336f8ea5608df321ee99cd5eec7ba79457a701899455e2dd0274c8466730574700580b947cca6e47c56331a781ba3b48a3e29188ca2678355585e39a2a155cf8748c1a892845156fcda256bc652976556b19b9509559e0928268cda821555714791d5551d5ee52f953702e960554bc0d2141552b08aa5bd544da8607099754fcca723ac9aaa4fc8a4953fdfa67eb8cda7ea54fb05182ee06f54a72c99c9150ec3960e68509505c26268f53f385f88aa20c535f4d7a6f29bb9ec54d7de0678c846277a52fb080a7254bbc02215852d38288e0e82252cf0168b0a1ee89261d1a90a2ee46ff1a286fd07bc23607b4cbb1a2835e1bc4c9f397a5729138c9e37689ea9528cba3a08e3a31b52c7238a4514b0c8d2171516b27a8efe0d8a205327ce5e376916a3278e81470c66688e4fc727b8aa5396c22a195a27d254d05a3968fc6898895292c515f27a8efe8a54e431a491c114fccfa14f915d2dcce8638f8e422dca3a14afc68a8f942a3094860a0a852bb180a22d4ace09678f92ab11b9f1d4a8e6223b44c633188afd4a6cda62cb8e3d1abe2b61aba3367585293535894a8a98876276a52549ec9122458a3228da89549dcb2249d4b372cd877149dc92665b8f3f3cf8d8d3d1cd6207a8f4549bdce28689d9549add8a1199d1d498c47a743525f1269d45491e8aa0e9523723288f948adffa7fa84a211d9a99489d22601b80767265227713807278952232c9806e0e951f72c483a5384c5a638451eb82d9da62a7a0d5479c6029ac51e3273a2fd473c68a9c051c309f81ba468c2ee0d5517f21b832145dc1ea083513342e90d39538905433da1a1eea069432c78a20150c3011802a05e4027010802605e50bb27c89ea241503701d907a312874120ac82a23241d79ea81d5384cf323f0a87a2ae854d2a0c9c22ea8a8240d8e111c0c68a1c050b37f58e0e7f8435309983660d441ef0c381ed42bc0a601581c203f4b6b2c3a1b61d0907a3fc49672caa3f9258dcca1159d0d1e7c9661e747c72da84510a4c9ce25882921f150a330a84513b3d7425d18a493aaca766354d572708a8d33bc2ae898889d331c9d21838e191cacdde3758afe67c8729288c9fa390434f0bb834d259c966288847e1209b59288c9666c884969fd4967126849e1219b0d1e7c79e2599a9e128a7f5259c48e331479f7839ab61229e311ddc7761e7495f397a58d225d15245782ae8a78a8a2a38a022538895) (ReplayFast.packedGroup 6 0x3ed8e4e2e2927e4568926637831e4ad8eaa0568e5285ba4ce49989e24a7427b49291ee183925a9ff90f63ed909e42a877e27091ca03d827a1f0829a45689260a4927d0d4d2060629272099a3e6634866a05f83524968a1a63792b50d4d20627d835a0628dfe94492f5062c35248183664ab818a3c692490d9d2ae062915e48b86a606283524ab9272097866e0d986a21988f1284f9266496903e47246634ad92722bb8ae24a78cd247a436727a8a6a3768eeaa0682850d4d2ae45a818b4a3818a4ab83520d9803a01181be4728a7a49c87161c6866223d89f22fa880603992061c5a802499927e84a91063e6816a97c46631c5a80262592060639c22499927e1c992590d9d272472836606392050d9ca7a23f803a01181be49c8aee2b8929e70b8ed63349c2a31f92b50d4d2ae06283523b983520d9a1a249243674998a520d991ee84390ee89892b60d48efa1c5a80249f8a7a198922e84989f249688f6a6246638968e523aa43674ad83523be8a7629e89fa0999856a4c922e36d8366492a20e19c90ee8988ea631c8bee1c085369b7436719883650d4ca7a1c5871a23f835249689f22fd87f916bc9f2201418b4ab8a7a49c91ca062929e0d4925a88390ee43da1c23ed85ae47b8a02481818e380824a3bba5ee492837e0b88a0a14a9a420568319280c9c627c87161c6a12648b82522fd8806039829e0aa8202180a72649245af06283521c092590d4ca7a4a7927247287a224085ae47b835243ba7fd0d4c77e0ab8352228a46231f8eee28092b64929d36885435389882ae27e817e0639206854a1260d492b648ba1ce49245af1e891ca00a803a0a280f66ad418b472927200a8aee011803a88b925a1149876492818a47b812203d85ae0d78b16319998916bd1ca49c804600e81be481818e30c9955062d2724728716011803a19892be646836e06f920649f96ce063818a29398566ed8a5e16b922d61de22e49687161479f7208098ce61d91ee49f89fa2939d36481866668c5f7388389be250927e2939f7247b89fa74d9206854a3e63aaa1264ad866a394a6b648b5d3788390ee0638a5e13f824674d92b57dcd0ee0aba1c21dfa4ee7dc82ee481620f1c5a20d7dcc9be948920643d91063ed8f9a7dc91e607682468f6922d633e22e49680f61478716080987649fa12a4418f9a077815a633622f23a9895885e152481620f84aa80249f4eef31c8c7e3bb92b5873c6729d84e03092818e380a711717c90277053137c29ed211f9df11bfc35e1bf468b1a2a2f10a9e4fe0a9530f14a86c54bdca76099a3e61a7aa15485c9da8a8520348580ba4bd51d72409b3d3ecd30e4c48dbe27292721df836294491d654186063ec920227b826671761bb09f91a1869df1e7e88462825494b08f894930ec7161c689e623c8c39868cf161928da29764eef3768eee9be522b89e92291c0c11e2fda62d0d9c3661c0619b03d9965857c9b225a51eb31f91e9854c26674d613f23c98953c4c9ea3c4a2d184dcefa97661331c5871e21e4ee73768ee68a360a718aa0a584bd26a7eb61273788a7609fa931848ca3628a89a5847c1d62a161133788df23c861072c287ba65b602f0719c1d64cc1c664c5fff094860a9d9a2be9df4d5f0e18b66357592f7ffa02e1699ebd1a2c97e1a28959478c25264b4fb319c8252478a8ca3ec49d7a558cf123bcf068dda2d223b89d692f518f371866e097918d410d042418592f03d89ce180992e0aa60fb182825237186729875283397928183bc80a20087524b2506f292885a92b4deb3658de918ecde218e906d392cde22fb863a392583336f860e8c798313fdcff689560db19ca312180a35541bc9ea3c4906d210e2620ab8c7e210433319d8331227c266634433331f889e0638331835c4da135834d82fe22686d4d833608d7e91660bb31fa751829c27e378a4b97dcc9ce8a2543b063877e092a492478500b0e5839210d4cc300d804206f94391ddd00a1dd418b063818a0cb8cc12f1cdde2f18e491c0c53a1c052ef105858d204c062204428700e804a0a1a931444c22a40e42ff36ca1da25290da0bf92ee16550330cb8fb1403c0b287281963e08ffd004c38a113900e40c9112004854d741cc0e9f8598321ba40d2c5df722c58c367eb51bb0a599812c5dd062c5847630d91ba75fa0a676060b70a5805a04060a7023886e05e910204e831524fc76a90b972e24f890623d897634788c9724cb5e2ed9c92447602b2d88bb6a08a1c9748c092885a4ad746c38a04c80a63c950e34388c8d744c5a63ea5d072c5846211d9f7230d9fae74c841210583ee65e9d8673b9ce72d887ba0188b1a2daa1b6312a82549dc07249d4baf44a8bad3cdd0823cd8d8565bc07265b4b177dc9cbe2c59972104a0a52c5dd1a7429f7272f9d121e88b16748858615c9c3a7439d06016829612381ea74083ee73980aa82e5d1b7dc9cbe103a0a52c5df7272f8b1673983ee8294b172c59f7272f9d121e880aa80a9c3a01682960408f6a)) (q (ReplayFast.packedGroup 6 0x243a20a1e885720d28e4e5f651ab45a854a5d8890e260896e60391aa0fb840e10597aa5f798022c28e0e46b917a882880a21a886e5f99806128968546bd8022d8963a02a854a5d897f61ee8bba4478f320f085a615b97d946ac54a5d891aa10397dd46ad16a58e96f2016854a5d8890e0a583ee10597aa60080aa2d88b0a38392ce5fda20a1e89bfd45ac54a104976144fc0869b050371358355404cb6e4044f133fc8fde47d4b272439035152c54a5f7913e0ff97aa10a980245a963a3c48b26017a0be0e9516b44f854a10997dd251c7ba2514f136038f12456ce7e604513782f91f53c4cf125f9503f28e831d152d7e6152903d404c9162448b2e981454b15290125c7454b5f9854a5ea84c6245891a44d83ca15851375fb86aa17f898626297da17b85a253b50371e887ba5fd96265fe476b02981ca03f454b152890e40d8fe63d9876a2ca8b1e2c98b125fd9806603980259587ea5a1963a01980aa44d80fe03e87a20a5809a5bc476b152876a134913f40f97e51dad7e61da903f11f97d11dad0361da97f601d96d6491980a13585491dac76a40f513707081ce5b584d25f4476b3fa90e65fe8092243998221b9802a68876a2d8980e1e88e0e2ee503740d890e44d454b243854a44dcb2a2c797f6601965640fd68612597e5152c54a3fc8fde40dc3a601b80665bc96862acc30e5c7454b5fb85aa243854a3f08fda40da3ee0f098022ac83a601d805e5fd87ea58e5037243800202a83a647d963a2ca98021fa97f5152d7ee16a898617f898a0ec85f6245891a15897da3ea8aba15250131bb98113ecc07a244891a04d9d6d3d1cf125e584765d84f1312684666014eef5be82965914eeb58d82965bb4ee75bd829658f4eaf25ba6093a9cf7205b4e9b2d9a8629428c8d393ce123d64e03321a861360c1ea3cb4c873ff8f820664c833208c86360848e1189ae1360daf61169b59321cc82124845e1229f11320cc823219ada11d9b0d321c4a211e9ec5320db227b684727e54c3b161922930ccd462414beb2438a492e2c4fe43b48b729b898222d8a492dad50e2414aab0f08f2a44d4a5f3c88e2e3a34a1ba499b15280c7ba68d47471ee8745256cd1e9c5495319d8951251c0622da47c32ca90351c2cb223d14703041913d010c046010464719191111a2c0e65e946832c8996d0dec2820de46638eb80ad18cc62218c43eb63583e9111e92a1114043010a6010dec10e8c0416319d81610dac23ea5743679f7a1290d4c52a40486c6282a5aa41a434b0a581010b7ca76292898a0d242a72628a490a8ddca0a88cde3389dc50a8dd463369d410a4c8822408752221427b3339631091c69e33381ba0b796323ab92a1062c97a85e40af09e92b606280ae09192723c38f0a4a3929e31f8336472427b0628ee202b418b49280ae091818a49c91ca09e928e24d833619d866e31c92b63bc922d09ed1ca492827a47b860e50e925a30e929e0cc8ede4ad427b27b8a7a02e837208e92664ad951e0cc929d02bc27a02b824606292724a3924aa0680ba47b9266183a156496943a472427b0628246005835102bc246062836602b8c3a091832649c804600e81be9e6925a472818e00a803a47b812286640af09183260628dfe49c804600e929e0a882020a9925aa8489ca2ea80ae06f91ca063a52209e9bc502bc18a0a982464a380ae0a442a7091818a0a983674a380ae0d442a72798cb50a4d29e37f82910a8c2a2062928e09180ae0a94353091832649c804600e81be472818e6f342a777083160c8a7ae9a042a34a7818a37f8cb60dd89e60a4d25aa84a70509ec37a47b42474818eaa397818a0a491ee0a8924a183920609e928e3aa8e520d889d249c87161c692b60d4897e091827e2aa922e9a1929e19ca25a0808c7e46a91ae60c8b963ed82a649643530a8924a06292b636f92060bb827a4a3829247b860e3aa8e520d89272256834619a817e92091ae42a83523c1929e8bba906496a3b6499435348182ee09e928e0d8818a0a491ee0a8924a18392b63aa8e52256866a92091ae42a89d236f8e1a35e831a46a8dfe00a80466ec8e92496a6ba2ea8fb10a8d20609e928e0d886890a4d20609e928e08e8ae20628dfe0998a7627ba9322bd8dfa0bb82660daa50d09ed20609e92be062829247b925a1a0922e9a491c90a4c18a0a482a291e927d0a8c9c24bea4210a4c2924be927e84a90f63ed818a47b89c20a8868248b429335e8716485427b481818a27092721c5871a492835247b860e09e829203983662a190f61988d7a1c0927e27688062518b9656c470349291ee49c818a09e8662270860e0d98a861e890f642a90ee898860e46f870a63792b63aa8dbe3948e1e9338e9a3218c82360466306289c249c860e0d98a8643d90aa4a28cc648b8dbe09f92424ad436727087161c783650a4c60e27087161c782920d9ca062948a4e499927e75989e26378d7a4a7a0ba4ad42930bb860e27087161c78a8658590ee43c90f6080a26241590aa) (ReplayFast.packedGroup 6 0x9518d5a3b28e1619a86ba76583066d989b6586816a4ec49b75d1959d1aed4ba53894e651f852258786ba26d94d91b0e06a4f293ce1c993c51afc6be1b0852a4d2860e4c55d3752795e219d9571747c3767655cbf0df9d9570bcb067695c2b3a390a24d759572c59d89603dd8a6559cc91b3de366d7846a7c5467b60386d21b3420b19e8209603d80e8145c231b986e27655043576996e094860e41086bd387cdc61818e1d6ffd9da0709bf56f3cb660efa50a3225bc73839f916bdc01e6bd477718187756f0c7d22fe4ba31818ba16edc51e14893b5357cd5e4005aff32683d2142572f0f4972d1aec6061ae92896bdc8266cf5ae32a787fd6b6e60e239a61683b5ab72ca83a5465cc6221e4e1b37186064658e19456e0ca82c8a9e7674c8f2d98c8d369cda645647472c38745693c4ea9bd418b3b781894afc83a4af404300b8041660c0926604c9f3b78c9d259c06e25959cf19499cd505c996505500f04c900d64ccb127fe5513693951207299313b1d2ca2024df3071996509ecdf209e48af22b89a539ac71a1c798010f5ce6a3b142830a083d617c435319b835168dc6a21cba05156fcefa56f5a33378862a39159f322f80ad0bec62a0be53af23893ad661c4ea812596f19c9501655c49e6a3549320a88f917be0a654142fb1a485ee17d85560f882f94c3d48e1c99491454c6024c34c7f31f8842454591b234a429640e2ba39145c706e85c563ec4be7c758d32d08801633d6167e84e833978ed138ec69e3b44d9b38e8d9a3a0589733380ae8a15877a3f9505069c1a606c804d3f3c43aa318441074cfce3e481d160ce98223f581328f8e85602d80a7e886d6814580b1b798091ddc9c21dd580f1ba9d79602c6ee7e158071499a41318cc56318580323280ad5f8c8ea5f857ef1878f02368a35e5fb57fb3768ed15fddfa21ba9d314c3c67227186be4c392b95fbc61e3c08de23688e3e1bd840617d530f281a4d92abc36e76547772a3a2724c345e30d88aad177c5de17887755c7da76729847a71a56f311e9f1d2e9c0ae29b8ba54c4d3125c784665bc571f5c79e295f9c0aa2d8a71d5f7d9da11999c15f6c80ea1157d725d897a2e457d369c993a0a59b095ead0b27e04b8f5859fa22e39b295e9df8a6c584727b3576333f8509585d6167c7848a6c0572f32685055c7d3121169e095bcdf0a1159f8d5bbd6ee5bc846611f9d015bcdcc21169cbd5bbdcca743845674c5553a2796ee5549fa15bbe6be1169e115b5c71a1c788ba02b535f4d796d65bb845a1239df95bbde0e11d9de15b5d35e9bc849aa4e56cf5b396d66c2848e6d056d7128848a7de56cf7db9b3a124a00d5a4c13e87d968b4288e895a1e9d6526563f192a4f5352cc9a352563b01d96372ca9245326ccb202b8c9958ce6e258c9b621179f1958cc48a1169afd585c45e1169b65288ca2260a969211c97d5288ca225fa848a5a24a23117845a5a8472b27e8bc667c872a28855b32c59d1d547d0a2292550f14681ca21154ef3338901062c18a88141d7075a115518c58aa3e831600c8e21454d15233c51db09a91d9516cdc68ec543b3978ed63a2465b196a78e0b2541f09f869296252fb3cea471466e7d2466972d4bdc9fa195a3a94afcb1a01a874149cc33e6f081ca74f5243104886a4904ab703e8ab6a214ea73a98f5d490e20a1058809485c46a11c977947acac6a344abf0158abd46fc9de1dc51af27789a546ac0ae8c98cd139be6ca9b489ae26e946139ace6a39ba2869ce516b13e9eb5459d8fa3379901456c6529fc504f02caa2d412c5a65414fc312297b10f1cc1a0f14faf12498b5363c39a24589123068b462bf4ab34148ff9153cb5e2c28e0e661454b1698b663ea434b0d28ab246a434b5f9834a5f491ae5bc91aa152976224396565fd854e159857e5f6870a603454f45697e60d297d25f786b646a890e59597f615396f2262896e6038fae2498b225078d8e0b5454f5bc854a5d8834a5f48a36243898a25b86425f7854e15c980e3eb8fc25fd89262c88d8e0b58e863c2945a149937d363d1aa15297620e48fb210883f65b598025ea8e0ea1191663634fc346a97e60d297d2243965646b4faf5f791aa28d890e3eb97f65958e8d3ebd80e5f9834a5f491ae152976246a829658e97fa0a28872108a48660087a23839275153d6f25f6854e19097de46a854a5d883920a5963a3ec83f610896d65ea9802169a8462c9cff287b8545153d6f25f681ea19097de1a98b265ea85a6184904a4138f323f08fa215391762ae80020f04b275f696f219091aa152976228e890e261898a25b83f60fe963a0b5916a600805a2c9a20a45d97f63eba8060c5835e2c3908a50f93c65d1874146bc48e60151ab0d297d25f9848a5a142db262896e0b5830e0b6516b243898225b8806202886e45e4e4f056903d0d2d16a58e854a5d891aa16196f201683ee10384165ea97de60080aa2d88e4e5fd87ba0d28f5a3cc83c216985725f64e4f02a854a5d885865bc805a))) (q (q (ReplayFast.packedGroup 6 0x23f888e440819e00583151f5cc9281a84168228b06023a2c27c78c0681e890623d8cd634787d6223a09e4478b5e4384fd31528ddb5a4a1a5366c7120134c8fa21a50a3234aaf825854a0d09e3e2aba09678f846e7c784c28278b1e6868a7a36687a281ea2c2022809272ba06a376a08a25988dd376e2c2024a06a1e884c28278d4223f888e30084be12d9c1e7ad8e9aa1887c31f08ff1366e0962c78a7a81ea2c2241808a0249cae81a89661f54c87024a2c1237ccdaa1947d73358d42347a08a82787baa19454b321854a81a87d6237a47a44f48df152a06a32188de2f2e47a45e48df152a06a1f58c869f59b662d087a278f9a1a11a9d067c7a09e30684be87e9efa7078cd68228b122d790ae9c68bb51f5c54a81a8c861f587e281e47d78259b661f584927e847d7321854a81a9b66376917a2769a1a01583ee103a8de08f87d67ada01615c9cae3e78e127fd47d7247836a08fa0163669cad152cc861e89b662f287d60e480823f49fa2124a09681e87f68228b0e633a7ee04383f610688de3419eb680580ae827a1dea1a856e4479ff63cc85493f4c7d61048bc91f5e7d66d98c862f28dda8259e3e0d08a7a11a9f1e81e8d361f588fe390c4c2a3c884d2f2c7223219b666868e427e8a7d6124a096633a7ee33590fe3068b460e488022f28cfe5b592f93c6d1263d8a86a03f876a82780aa45a9c1d390da1a6d9806a321834229e98c66328f1a3f48b46741904234d8c6e3908c123058d5a3a188fe0c0857e15ca98272b84ca8059ff67ad82963848f9e45d50431c8900b10588013f4cf1a6869b6632187a28258b1a4af9086422912a3da847a7c784b67ad84168228b6242b8bb67078cda13ca09d3c6da1a6d98c861e89e3e376a09681e8d3611a9f1e12fa1fa12d9c1e2cb9eb60708abe8224c874028f1a0d08a7a3f4904247e98ce10883f68229eb647f9b6681e88f62238c86707920b052884d321c12aa1180b232151ff3069fa26d981c681e9c1e34184ea1f151fb3c6a7d543fcd26341a08a40ba09d410db663c69fa2124a0969f5a7ee585500b3c69fa26d99a1a0d08a7a3f4a07a2418d263418cd6822a09e402902f073845e7c780561ee8b0ea1a97e644a9eb63d990ae1389c1d402e06a324a7d53f4db663c69fa2124a0953c6c5360d08a7a241a079390c322161a2c60c64e1704b812a3854e2b2d0a525385d8fa7074ddb1279e3d366c2960854c9f16aa8592fbc5aa8fb4ba781a9a1a7ad9ce68224aaf1219fa129fc4c24aa4a1f8899a1d1bfcba64f1467b1e888f516ec07a0c7434316e867a16e83424e085367e8851e1bf956d1aed0ce822434316e834219ec36276543431ae85ba81e89b619e98c624181ba2278e4255b8a1e42e9d9629f8aae81483428f095da54086024aea0163948e2a3a14aaf65b95d929fd1fe47e99cd287c67a26d956e06e889e390940a575904254049b70bb82451aec8fe81e467b0d79d9516ec6ba16e867a26d863a765867a26d8a1e2ab8a7e4864ba78da943d2abc63a4a04a1f8c2a81a287933629fc5361479fa1287d3c24ce94ae52a80f6686816a9219b6526dc9b668d8c9e2e949b719e8caa32b85363308caa02baa3519edcbe1a189fa8e48e4a68d8c9e52e45bb16e86ba26d8a1e14e8a7e3c6a9d619e8bee402928e43f4a1f3c6949926ddd1e1a1d28652645bb1ae85ba74786ba4a18aae4f494e61a18e1651f46bf02e93a91aec6ba26d9cbe1af8a1e66e8d99287ca1e66e915e327c6a29a8a051287ca1e3278d9b4579a35327c9ea3978dda95d943a366a545287ca1e4578ba5287d20a4838c9d1afc6ba26d86be487928240b92a6577938a092852a57995a619d954a3f4905e2828a1e87152a7504902f02e95aa36f93fe092860e40b528355d80ba558521f52294a268d93be183862280551834c39495418c42e6864ba753186a251ca88a81446bf1ae89b672f86be41891827658ba6486d38a5d193752e9dd962e98e1b57797465684ba7765824a3978e8a2578b3e35e98c6632852a7e8a4a6386956a8148fd213582e285e8d5a2e992a68c64e1b5d189d238694f5460c6ba26d9cbe1af9d96460921a4e697464e4521b3978e8a2578b3e486921e1499fa1487d2ea4b983d613584d285e9c1e266a31a063882a57d521b5d19561460d53657b506372f86be76594125d193fd415d41a02e94251b0d32e02e93251afc6c24cd949e76590563978e8a2578b3e35e98c6632a54685e8eca36d866a1af906242a8cc6534921a48794e28c650572578d7a53094be52b933a4a0a03252c8816929947284e9182415961e52d8a56865528352f94c24a0a79e52a46c33978e8a2578b3e63198ca4f286c24c58c6e538c16a35683066d946c39e19bb2a7d86c14a1d59e02e95d526ddd1e1ae89b64a3928667349b776589b64f494e6385a67e51f4e17182864280546bba0686ba2ab8e1627e949aa89a0528a586a1385dd9652689b726d95d51aee81a5fc8aae39798c66328e8a3a18d7a2cf8c6e) (ReplayFast.packedGroup 6 0xbb837d29fca7e7e352875229979410d0424a154b73009bcd52cc9a25db54af70584626fa480f203a88552ac74e86f549b3669d31525df0a9f29b51522da8e0709bb9451c0c2451547f3a59bcd433c0aa43349df27789f2882543f134a415509c2660d5541b95d84d68d653d322198314f2c9021cf89054f1d9c6683847a64f4ecb13084ba3b24eef3bb9871385caf61c7989638553ab7bba00e11b9e15037c81e037539b0c3a12d4e4de3611b9f154bad2ea81f533b6679a0e11b99c54aed2ba81c532f7c09e2211ba0494c9c30e655530f7059a5a1279bd54bcc49e6d252ab4aa9ea94bade2e11b9f0d4b9dbd611b9be946bc90e46b52e381c9e2a1279b514afd8a61f59d814aedf0a11b9e294aaddd611b9e7d4a9c30685f91fd4a1dbfe6c347f70e487f54a0c8ce2fe521f0df99550aec2ba0df521b09ca18d483c2720d551ff4bc87d547ec1ce6d44a7f29f9a05366cd9a6ee51ab3d585f13c4c12a3c44ecb4288ec93b0c98628d8ec145ad5564b8514326187d543fc36a45e50cf01580fd41fce4e5a750637ac9e9e2499c55410d04264f81c665748cb25d88c9410c1ca0739a593f4c0ce06f4d9b07299790f8c3e23664f7773284867624e432d78b667a94e171c69801376c7ba4104a7f0729c0d1f5c306292454b0a591750d0ca7e0d08f760d0883615287d63768412686841682284ce3f49eb5376e07a78f8a7e0d088726d98e169e84a7f0d0854a1f5a096376a08a29f8e426d9502f1279b6529fca7e78f902e1049a1940bc4ce7ada07a20d886e3f4c94681a4ddb1f58dda1524e4313096f1385c54a13087d5376e0961058a7e78f47d7152834220d8e421f584126868dda8228e167ad894681a8f7721aa0793c4c0560708fd1385c54a0fb87d5376c54a10587d7390854a0d09e3e1f59c1e12f8f111f5de3e385a08a3769eb62c48e4282783421f59b660199245376de3e39083423768f11385de3e39083423858f137c7846a1f59b65385c3421529e3e1019eb6827883612f9c1e3c49b6638580663f481c24184f1387d8e43827854a0d0a0963c48f767c7846e3904f771048f75256c95aa144f778259e3e1279b6612d9eb612f9c1e2c78f6e41fa0693dbc0764914f13827a096152834220d8f6e3dd9f1e11e9b66105a08a2c1907e3c44f77686a096152834220d84b67ad902e8228b063c4907e6d980563dd9c1e070812a3f4502f10585493dbda1a78f8f6e40b9eb541fc86e81e502f827a09611b9f1e0178b1e3dd92467074f7712f85493dbe09678f846e3769f1d3c4da1a3c4a069376c4b6152c54a81e40032d88bb644791223cc907a0ef80021d04aafa42a869152caae1529fa20d0883621a887281a9b6601a8dda585842282283f67ad8f6e82784f2707812a0718f76a114f6f1528dda2ab83f67ad834221c9b6621aa06a01a9fa220d8f6e707812a0718fd3a188f7788c816d3dbcaae0d088727e8920a5854ddb2ab834221ca7d52abe0967e88dda3f447f72d38c99152dfa268687f62ab854a81e4ea7015812a3a990ad152cb460e4834220d886a21ca06a6d9961601881ce306854a8278d0613c9c1e029812a05b8f763db907e3de88128228b6e066888e13b91a9152c34221c9b66073886a81a806220d854a82283fa7ada8863fc8f7205b81262134aaf7e8a0962ab8fd31249b652abe0961fd9fa2869a07a04f834221b8aae8ffa09d2abe06a2c69a1a0d088362aba08a3c4d0ce204a90a2374aaf3008cde2c6834220d83fa7ada886256cff24428c4d1fdc3422aba7d61f5c87281e467b8be9179152cce240b43430d0854a1f5895a19e87f6390c41278f47f781e867a256807a05e813670781428b09f1e29e98c66328d361fd8e4223fa08a9f6a98281a84ce01d9eb62d88f12872467b2568fd2108a08a0fd9eb62d1807a29e98c6632a2c205e9f1e04d97227078cd6a11900243aa07a108a08a2d1a812438a06a8278b0e852a02a22386793f4c95a01e8f1b8b09551256d8c66328f1a256808e2d1a07a390cd365c88179256e07a6869e3e3c6851a30d8a7a34d890623f87a21e18e427c790fe8228b123f48c722569d06707a7da81a880626a84ce7ada02a2518cf29f7a7713f4da1a43fa08a3f48b3e9f6a0a23a1a06a28fa98204d817a0229cae44fd222977a1053f4d8c66328fd231b50ff63198ca7be8fd335683067654f1b29e8f1a3f450e3341a5453c6cb4602383927e898c6632a2c2430817a7c781365c89c1e3c690e23548c0e32992f9438c08e8b0817a04d83fa5d84f1b68681ca3358d06349a09e8228f1a1e890422f2a069410c0622c3876a9c6a8693c6da1a32488f681a90ce22380622c38f1a450a1493f4e1f655447d715287d63f4841278fa09601ea2c24aa47f735087f62414aaf8259fa21219e3d079c1e608347d715283422ab8fd26868a7a82587d61e884168228b06023a2c205e9f1e04d9c1e02983ee7ad8b6280aa1ca3359ce63ff900281a8f824398bba81e808e05e82f60498a7a)) (q (ReplayFast.packedGroup 6 0x12804600ea322170817a178a7420d7864a3c88e763208d4634696d5192c04600a817a00e804a8c88aee2b4884a31b864a2e3484b9d0835a0d785e200e804a011802a8c8948a30e8e91178c2ee0d88319170ceaa02b85c219888d239d85e1170d28e02b82ee170871602ba68e45a80b60d48f22212815a2a0c71602ba68e0d480b64ab92b649f929e36f8a4e6908a8205fa162496484b1c580ae9a3803a012804600aa3223aa80b61c791d221f884a2338c3639d96164a392ae49f929e4968a4e8b943539f18b8a6378e5e3a88eda2be928e4308e168fc920602d924a4ab929e472922e1818351430d8de4309205441ce7e32050c33a88eda9f1916a00e804a011802a8c890c202d80164ab50c32589d024319d3211c9a8621c90c13a8ce5e02ba7c61c5802a012804600e8ea29a3a32245a910675480ae29b871e24487d62e3510702b8afa333943e3854ea33a880b64ab4ea363792062e298de39a89c22948e5e02b8a6e244871e29282e22be8cce385a41605f866a5e68a8539ac0b648093092e2ce5e02b8aee2b48caa3b78e8a31b80ae2bd8afa1c68ad2625991902dd5be02d4a0b27186761ce977246d8ea231c8e6a05f8b8a2a341db05f8e69060c18224991ba75a41836639d7502dc0ae2bb871a2b48a0a31b81da21c80b655b84da060916a430c0ae29b871e2449d3e7f38cb339d87d5076caee2b48a0a31b91d21c7871621f80ae2338942060916a32c928e47291eea0b929e30d8a8e44190fa3e6a36233c8c7239a817e0769259282ca0a3688efe3a44a0b282884a74290ba00a9a9e1c5804a011803a2418bf695384128c88c81282c942060916a32c80ae05690c2198a13223391ee4a3925a472927e68aa129192cd3634296d5170c35e473418302b871e1c68f0206090c214ca87221c864a9b186f5060cf02615803a012804600aa3222bd864a368963e06085624bb8b8d060cf023688182192a35e58f8de25fb86d61708a09615c31a368a2c5282c0462824cb302b8a6e6158af60128cb1742d56e5b584f21368c816a7d22a769879d474c0ae1c5871e6a7516b45a852614891d144bdd0a8699ee211d9fdd32cc562195822a36885912e7ca522a2492f32c96d51ccca42239887d093c2022e7824e44b873224b4693188827e1a4a58a0f283aa783c07e10f5e03166842268c4be31948be29845dfb26785f133bc9c633ba18145fcfbe45fa8c1778c48e1189f0e7c68e0e7bb5d0b869845a1239f5d4acd2b27429e7611d9e01742c4661269f5d730ca9e30c5bdf11d9bd1699da6669484a26f75a6712684966995a7f69f849a1259a9569fda7e1289cd969bc45a69b89266ba5973122847271989267b34f777429c3a0a599711b9c6e61ba8f76497dcc211f925d730dcc21239cd9772c4a27f75c8b14981d55fdc4727b24f773dd97f5530dc8a9e594c1769c4c212f8e69767da9a6ec88f9765e2de9e44f4b63583e23d259eb02e93e137cd9ea37c81ca0739a696ffd92a63c89265c445eb04385e96bdc9026bd41f716681f616354cf37190f69979bfd377c9f23774a532948a4e56653474c094cd1afc6be4d1587b50480164ef53d74f5946924cc9ba24c535b4cc80ba4d64b9f271824a2e7a10d4bdc4927e34dd761e8da24bd8dd69e4a35e108a56575be3ce2a15d432c89245385cad23855d1f06d9d1d01fc08201f859908cc232a7b4a832a0a41a8b95d1f1e5870172fc39e8e04ddf377a3d570dd5525a4a7d5708c652166590336886523988e669e48bd60eb99016d1db9a6d18e0e6ea52d34b4a01568ae7aa68a57f770897f56ffd0f642a860a97aa3890d1c3464db54e33b694e13a9c1c23a94fd70218fd56f3c9b28de561b2469619237cb06237563f3c0963d5c8e83e1744e2b21d8e291cacefa1ca55af05c9721490d24245e4f1706e80ae9614a0b9ba884e1e7495319d8951281cf1656b49534168952870a2622828a068f85a372499d391a6c69a8f95a1f294816a8474f871a6a1b93b2c13e3b249d727586c9152c05a1524ac3063832e3e1816a2b04df337c995167cc522308472f70d81c67f841631cb816165be91aa1791a963ee8be1435447332a755508d8fa50853d74f580ba51158fb1829505633c29665d557b02e959951ccaca9d1416355e816251c58cb242a15d51ce88a51c58031a495054f0cb16a6c434719d9335069c27ea4681a60d1505741593c11b0c6c24c54ab32ac86115d8cd62917410b0429b3d0f9c3e65d857f321c89055dbdbea11a9bd5579d5e664f474701887455d8c6a21435747319a4ad5bcc262959561b0bc8a4957de06e68187ba81555e7671846a66755db6b39b5664f89466d355a31179b51567c2ee1a8556f1c6871e67c556b00ba679555e9de0c644835de9826120969d552c136935548b522832154dda766d389266d855030d7832153dc98a0b552170d292165a74d93364a2dd538e3ca85e54d378b9b5611a9f0d531de227c0846a6d254c37229a8d52ec17288aa57d522c31e) (ReplayFast.packedGroup 6 0x9778681742dd0a7f145bb90c85ba0485d5308d821e0135c2b7549d6a70a999975ac486123999d754d9e666b847e6835d0b1269e0970ac49a67659a711f99a5708c47e7945bc708782360a15b972f3a5016bedb8e1239b196b6cc0a04c844d6abc136034804d2f7cbce2f754f725b94f5529cb6e5295a9f2708e0ea2ba7714a0cda27084af73788af520cc8aa20c4e0302c8e01090e49609045cf2db928233445cb17385ca1414b7b2db8b7a14143130bb889e0d681ae06883110d3c4be12e834d614c69e6144e4b3be8e492e2cb8a56658530bb8a768748a4a262898669391a10c4d1ba0c4550f07f804d211d50e21181c26c6553761495367ea845a7ca55371239535614e04a7c084627e14e3f1948bd638f56c75b1848a61459cf25b891667348232b688224815a9b2e48afd658cbcea8657e77e19b4a1179f01578cb0e1ee97e53fbcd161424dd77ce9b8611a9e5508bd61e2508f21012c04a08b4be708b8f02375422f55c822e0dc996268a83268b595061a895de1938fed08bcbe63c889fa08b95d268a95e2571822a368865699695064a5de0216d4be7a068dd65748be6577953e5279d360059daa1a886264a5822a9e2a2521c482ca5af82f601e804d56dd5ee4c096052f9d57254f929657795e252780164e1a78a2f9930a74795b5375c22a8e38656375519b5738515229c8a684a4d9f367a8029f6919969fc39e0e4822a195858969cc7c61415a6f3c592194c2c1764c2404b0db804968fc2260868f1568ad53e52759cf2f5998f4ad8e4565cc34a65c845a115977965cd826119976965bdc2a04f935d64dc35205859037a699fe80fa046739a04963ec80223aa47641b58df1239b9561edc6611c9a711c7c2f21c740df037952f334952e63e40df03781aa1405857022830a887a4ad585e376585580f3e891755fbda861239a95502d87a50256d75b5848a11699355e6da1a675847265457936549b866b589466e6568b21396895e3db1e11c9ed55b5d93a11c99c158fe00e383a07d54dc4767b254eb54d94ea7f45537116848e7d34a1b58c8a1a80e95361179c6a2499f05585e15631b4a1b65c9a6e286403b00e961611d93066f19f6d585dede7b08e0e7b5556f8309f2611da04553ac4767b554e34c0962d536e07278a84867e354bb0a5a8d6040525f4979d8a732848674c54a73098afd1a4cde23d585f500ac02a1a44f4b00a8f4906ac02a06a543f00aa49d381c02a38142fb00a82f9507c02a640541700a996d069c02a069534700a94e14c2c02a52e43e300a83e146ac02a46a521b00a9219483c02a483519700a91954bec02a6b64c6300a8c611cac02a1ca52e300a92f94adc02a8ae465b00a86594abc02a507529f00aa5890f5c02a0f5529b00aa3954a3c02a6734f3b00a8f3909cc02a09c4ca300a8ca149fc02a8cc526700a941524ec02a24e45bf00a85bd496c02aa8c524b00aa4d148bc02aa8d41ef00a81ed3d5c02a3d54c1f00a8c1d2f5c02a2f5520700aa4dd18cc02a18c520300aa60d47bc02a68f51d300aa57d473c02a97551cb00aa3a146ec02a88a424300a824145ac02a8c6513b00a91390fac02a0fa50c300aa1dd40bc02a85c4d6f00a8d6d3f1c02a8504aff00a8afd013c02a0134eab03484413a8c45a94a403b7f4803a7de4e6b39a9e661199f4d39ac49a11d9df5282ca0a4b84e1781b84a26e24a0b282849a1289aad32dc45a6654cb31189e7d30edfd27e484a26c74b9f11d9ecd2e2d4da02e96292dcc4c21e74af727e8e452bbc986264a21d2b8d8368ee96f52b4ddfe1259af92a0ca8278f9abe1289e752a0ca8240ba0952a0c49a1259ba1282de5e1259b8d24bda7e603406f01b8215244d78e5e48a49232d34653a484b32d83762329d9d1c5c97a266880621a8809198ded66bc848a7c3464734d922918bceae2a945c30e683929ba41d30dd9a99063c18e074a96d0d4c3629c8428700a839a99d41db1259df502dc02a3a4929a27a8b7102bcf0a8b2404b00aa25208a86460bd82f21964047179950500ac02a1c58db2252403b3839fd900ac0ae00e802a238892d00ac3524ad802a492804600e8a7a02d80ae4ab91ca4a780ba14a926630888d23f191ed011c5c2481403b17092060d492b600a924a00a835202d80ae1c5803a9a38f224a785224a380b628291ee4ab91ca0058a82056a78900ec5c239a802a492927e2e78ff643b8c7207684fd00ac5c20d480b602b8a6e1c5802a2bd804a0118ae22b4803a8c8884a9a3862e198a1322338bfa244836e0a1491300e804a011802a8c8853246c471b4ac86ef4d786ee84b462f1c6862d1c7c61e158471b02b871e00e804a011802a8c8884a1c688729b18a6e244a5e632ca9cd18bc5c20d4803a012804600aa322212871602ba68e02d8a6e1c78af62b88ad2474887e2338bfa809828704889fe18b8dfa0a1484b00a8aee0118ad205e884a31b8afb3c2853a2e3484b14c8c81170c5c2472472f38394a5192c72e6ea45c33aa835202d802a)))) (q (q (q (ReplayFast.packedGroup 6 0xa7c8ac24cb933e92b808e554533f3148e7e2cf8992263a75a4b8532f2618982245a75a4a64ac35afa54631b8ac24cba84e9478a6e0239972292532f2b0983281e8d5f2128d5a60f845a5ff484b0d2845a60e453b39f853a1b5a5e51bed8c60d284665e8411737d81162e4453b2cf86fa14e8c6d1becd5e0c58a4228e964e39f86fa87d8b3e7418e7a314a4ae134914e21298324604d5f161808a5938e7e87d8e7a92b8d5e631532b947850d388c48a1169ae51bbc6ee39f86d314c86d21bba6ea65c96fe38885994c8cd5a31b8e7688746d314ca6ea1bb99725bf86d2388ce7661546d31ba85329ba86ee258887205d861e1b48f0a0c585960bc871e0e78e222b78aea3b880dd4c6c13605ca9814c5c17201351f347ca9814c3c8fe3c752fb5d3971612697354bac7fe10b87f94b9cdea0fa52c77929b72125a0494aee00e11e9b392fbc7ba20480627fa4ab316a8ab22fb51ef11c9a91478c322a4585863a347971e581b622f51df0c691a70bd884d460dd167608466734514f025808e0c850bf2c79cee76392466ee50a7796849a83c509b7349dbe1269d8141ac98a260891a779505b25d897e0384fcb7319d721269d61255c9564cb4e4b6fc92e61268e493c7d2ba3c784761269df13c7df421199e5d39ad99611d99ad392dbde6fc4e1f2c59dc5375db8e11c9f41367d76e2f14d5f0d28ac71199715298d30a29841db53481da11c8ac5342df56823846679b4c4307b83512f1da5669484666964ac71199ab12b0cc168c59811298d02e0c64a173c78376190a2c9284ce6a4ba4647191a6e927adade6c2845a6ce49cf1169b1d272c4766e841db0769af126eda664c3402300f802205e49b31b7832126ac4667cb495725584761199e49255ddee1269f29253c07a02282c9242dfa27729b29238d6921e7472b18f8729059ce860598e9120fc6721b1905a41aa2628a7a6d6896472b27e8efa1ca8bc62b28aea08248230c5a90e0c648173978ed647b8e850f0cd5e0f047bf2b288211ebdcbe673422f92a822d1a4d8d61a4477f72f998d02dcefe02d47272b98ac51bfc06257846c30e59aad18ec39a52942331938231181c08e55245df0e78d6a2bf43e338aa47a595432f40b8a490aacda284d425f27992f9096c3960f84167398929902ec0ba3c1a30a677948e02e8f06a0699de4ef80ba0aa8f068c299dea0688ee29a80f6587a9f60598e8a147918263c9a2e7ef95ce921841237541673c1a30a23b82aa03d8166587a9f602e99dea068a46398825a097918268b425f55a85ba921884e00d80ca2e3929a3429b95096ce662918a36a7d80f6a068a6a3a4918268b9db616e80368388a964538df63ce420b4a691ca3a241673c1961e0aa88ee3c199de02e816651d95be520860e03da30aa7d947a1c9a06a68ba01e1068426795847e7ef416719c851e47840bb56f80ba08282aa19d88ee1478c2256e8ac256940bb08282aa3c1a30a23b8a7a23892c6059a9f6096959202e957d096c0f609695a6a6295c9096c24a19d8c42583420b0828f068c299dea0688ee29e825e09688e24b18166a7d93fe02ea98a517425f23b8a7a1bf863a4f7425b3c1961e1818f068c2a81a23b8a7aa7d825a55e945d096c8ee3c1a81a096a69a4ff425b29e88ee3c1a81a08286c20aa867609793fe8c2a81a3358a6a29e80ba295872651498f282b877e0cb881647785de42690a620f825a7ae9c2e1ef46c367a93ed181c20a19d82aa3c1a81a23b89ea39293e62b093e1097e30aa0688ee26a89562538aa2238825e18189ca26c86c23928d9e4fa46c3a06961e517425f26aa30a27489ce26e825e5879611097c8ee3928d9e546420b3c1820a26a8aa223882aa8c2a81a23b961e253825e19d9dfe18189b256691de512460750b91de50c420b56f825e0aa820a3f290aa3c1a30a677a81a23b8a7a77f86fe1df86c202e86064698e1e510851a2e5a66d1b0e81a504420b2988a1628482090aacf068c299de23b8a7a0aa933e4e780ba56f93a50aacf060aa961e4df42ab23b82aa1c993750aacf061b095be242a30a23b891ea7d93160aa99de29ea06a1eb860e4d6862280747af4d9862242fa01d0aac24a2738f061808fca29890aa3ed877e0aa87aa1eb8e1e4eba0e14c5cf068c288ee247a9f656f86c26778e961a98a7a4d0934a1c9860e80786224d686721a8a0ad298ca62373896a3f246c38c299dea068a6223b8a7a1b093224c592c627a8e4a367932a4c6937e1df8dce09798ca3f25dff147a0d92ddcb768865dfb0f29df977dcf06677c352178808a0d888ee881897e947a18d669c04246a57df5f799995cbc34a5cb845a11d98455cbd82611898b52b1cade2b185365cb474f66999dd090c74e090a74d656d95e11d9959779c0e201357670e0a1d22b297654ead3aa77d9de61269ef577dc46611d9e19769dd9e5da97975e5848e5de5d9f767847e1269845767d8b612198253d1cf460d298b611b977975de1d21f54847211833d56ac0ba56a5d6b) (ReplayFast.packedGroup 6 0x2856e161857a260896e0a192ee1a047ff16187b328d8e8d1dacba25a796ba123968d0a1c98625b800a15e85861ff8e4626087fa201876a4a9834a15b80961ec891a0eba9c20fd82864ca8ba24048d8d2e8cba23eb98252e8c48a12898451ffc76a4a9834a00285861ec8a36260896e10887fe4208e8d1dac98225b876a00287b20c38ef6258400b1ec8982261898a25b800a15c857e3938fb2201a17640f8f36105972e60783fa2fd80ae3b985f25048ba24fd4fb3002904e1048b4e1ec8392260898625b84220fd87fa4388b92363834a4a98fb2142504f393841260998465cb84a23cd968d393c00a15c8e4e41f834a49e83923ec838a11684220fd96fa62898ae61796da5ec80721c381ea04c904ea11527b41f834a14692a541fca3a3cd831d404d0e22e44e4f39387b2260896e20187fe4048f3641f908212396b9420cd269fb501325b89821ff8806393851a0e4927a5a7972e40486066514ae328e8315002cae2002903e3cd834a613845a6304ae3260896e1dac4161a0c412201400b1e8876a2b896f660d868201c90764208f323e996f6085821200281ea60685666078ee610883f6610a8425eb476b40f8f360d2876a11698a11dad03e1e893665be868201c908a3da98a63cd808e1ec87a25cba51e2d190e25b6876a14283f6591536740f8f3649ec45a0d24f371ec8ef532dcb9249e47b328e8f360c78f3632d88e623a839228e8a36245891a261808e21c93661088b3a10783fa1058bf653d972e04f863a0c5804e41a84ea1ec8ed23a38e8a15c8a5e9c9939e4e9848e62296665c3829650253a753d981e7168ee64f6539f53d98b66098eee62f8cde503536732d88720238392246898225b8806104972e04fa9c20134f371618a363a3856e15e858632d8392245898225b88723cd880648092ee306934b4a983493cdc986161857a88e8cb621c856e02588361e8839224684220fd810e104804e04992a60d29bc64ca934a60d984e607981a6108b2201a8d623838f361d0534b12298a263096da2c881c6875532b261898a17c96c25ab969a5a396965a096b659c8b221698e0e2ec85264d952a74a9969e116968d4a9c472117982532dc98225b87fe10887f92b1cac65cd49eb119967910dd34a77b849632d42ab14ca7d502bc53227a8c1a0e680ae190a782a7c95560db84362d1a8169fb86f619f884e00b801e430823e4b882aa08085862f38bde0398afa2e2db464b4848a5ea4afb39b95d62948a8643d8fb65028ad39a7829d10dc0ae9f5864227a8c1a2b48c6e02b9556a398a060c0836ea7c8e7610d84512b0cac21204437007814a054a1ae29289822cb843694f84e660ca3bd2b4cf0a2b44a07a87831e28e95cd27ac53202b89ea39f8b8d27ac53202ba6ea2d18a2227a8a0631b8afa2e284721179826356830274c4b8b281853202b89ea9ba8b4631b8a222e2968e35683026a14b8b02b85329ba89ea2d18a062be8c6e288845a5a78d5a0c09a8d2beca0614c80ae27aa6ea2d18c6e288834a35683026a0853202ba6ea27a8a062d18c6e288834a3568302740848a743466319884721179f91281c0ae2be49eb14c80ae0c8932a02b853258ca6ea718917a286959a0c8937e05a9502a8789ea2e285264a98a065728e0e2e38d2227352a70dd95d25378e860058f025724b8b14c80ae9ba9c6245e8a1a0c8937e566816a58c89ea0dd9502a8786a630d97a62c892a63a18f022e294e26a795c94a9c3224df816a6c389ea0dd9502a0296329ba8cd62818e6e4e797d210883f65e392a63838bb268796294e7d4564f38016517535b2f184966f4534b531847232d4e133848f9e15253434d0846a11c9c4d4d0dc6a1259c494cfd7a6117848a7c14e2338897f54a9d2a66b0532f5e9845a6ba49cf6bc89ce6d5532b1ba8b8d4a9dac61169acd44ed7e63889b1132dd4c66b984666a94ad302ba7d52b0d68e11f96791b6d2d26d184967879e7a3839e691b4df0a5689f8d1b3c6d21b341f307e81f216446d32b484721199ab914ed7de11f853902bc64202b453b32d999902bc53a72f80ae47a8ac21b48b4602391ca3a186de1b6831628e8a2e92b41830609c4270e845a70f4cff720845a71b46db1b4853a02b9cbe47a8b462b38afe1b6a1f60c28cfea3d8d5e62a4cff1b4853a02b9cbe47a8b46472830a2b38afe305a54602386daa7ca1f62928c16947983235798a51b4c6da87d853a1b495511b6cac202b853a1b69cbe47a8e864728b461b6867e7654ac314c80ae14e86f61bc8ac21b48b46023a5464ca4ac314e830ea05859902be1f602b8d0214c853a2b086de1b4808e4ca4ac314c896102bc53a2b0859a0c380ad2b0c53a3a18e62023817a02b803e0c38592999856114ecb3e39f8e7a14e8706a7c836e0d783065af802687d8ac2314932e3418cfe4a9913a25c898e5bf808e19e92e21fe812265852a70098916326513b4cb8b3e39f8e7a14e870600992a636591394cbce7e14ea1f61c1835e0c180262cf8e7a)) (q (ReplayFast.packedGroup 5 0x882962e580961258a954208a89be517860214f987e1ee9641393c286103890e261898a3cd8e4e624858610583ee15b992a64597ce17c986e38385a65504f37103898625ba3a9393c40e10494f61468c360a1890e0028e6e5c48f36517945650d940e2ea853d0a1c2863eb8ee63934f37624829659b4ee72d1800a28c898221c860634d9d0648d4e4f393828639f9909393c2861038e4e243800a882891624685921588f3610389860fb898a17d84123938a3226084d222f80e218c8ee53ebce4e40f4f3734c9bfd3b9c90e002a20a23e98e25c189266414e4f0a18096393830e26184160fb8b46002839224589823b99d062e4929a260817a947a16a23e97413b9c8725d04e4f0a183ee02584120e487ea1ec84da0e4828610480960fb87ea1ec84d226182860fb898a0e480961fa834a103856e17c8a363b48c9614c8cb728e891a262929e0584c972608986262896e626847286247b328e8a321ec47eb0fb8416260898636384c22e447b305590690a1c28615c87b10a1c7fe0a1903d18ed64238396690a1c7fe18e834a105840e243800a882841253d828663a988a5c3990e59987ba0a593f90a1c4760a1463b023839212d813e12f841241a4287105840e243800a88289862629872628985e62b84120fb8dc25918eee17c97b21ee85a64f742831c380721d19d1a41d41d3260898632d400b0748c96002890e1fa857e2d489161618ee615c8bf21058e4e18e939e0a0828661142831238281325c1d2002809e243917a0e4858632541d3074841e002809e074890e45e839215e8c953b9c982243896e00292423938bda36341d3002890e074891645e839228d8bda50f4e4f243834a5cb96564a941d3074856e002809e243917a0e48c9728e891a25b831e010886e17a804d2e8c22a16446831378c81074c682146800a243917a0748ba20a0848e5a7886e62941d3002859208089861a0851a027890e45e87220e4891a260898a25b965621a92a60d28d8e2f6880a17a83f601385f23258e4e87981d2169985e1229695393d8721229699325cfc25a041d35418522149937e4d581d2910a6690a0c00a146809e243917a2d48392245891a261896e62298665cb8ba25ae886e04f804e0a085ea2fc83fa18e97c245990491a0c00a28d890e260896e1a092423a3468300286821e8890e613981e606984635896564a9834a3638b5a2f698423838b0a2ee965a361468328d8c950a1c00a30d890e45e8ba25a3886e60e400b) (ReplayFast.packedGroup 4 0xa594351ffc286103890e002a20a62896463bb98ae1ee94351fac63a1ff8ae11ecca3a0c787fe18ec63a34c8d36642463b25b863a26f87b20c38ee62a947b3261898a10389be0fb856e17c8096104839228d87ea0d287b213484da3258ed232d49bf39389be40f840e3b99881393c40e10494f60a1890e002a20a28e94360c784163b998f60cf87ba63849bf104903e3b997060a5833d18ec63a10389be105988526fc40e1049642243800a882987e0a187ba561463b18e84120a1890e002a20a26f8e4e3cd82965c087ba1d195ea41d83ee1808f327498ee93cdc40e10494f60a1890e002a20a28e94360c787ba3b998e1393c63a39384121038a3a39f85920c78ee687f49bf10489be105966126fc40e104863a53d8e4e30d8286146890e002a20a10598e639f890e261896e391970a6448296549945e5159a9e503463b1048c360a1840e146890e002a20a261898a16184160fb856e17c89be3cd863a63997be598991261880621698d623d4953a6a7950518ec986262840e17c8286243800a882863a383986a63b97ca1ee85a65464f3761f9642616988e6218d622c88f4e1d149bf0a1890e261896e10385861058e4626283ee15b85f21048c36146800a))) (ReplayFast.packedGroup 1 0x2871ec87ea0c3841618e8286103890e002a20a63a988a64396665c387ba)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,2021313874298440231),(2,55415461),(4,1053377534128611415562),(8,53552781),(9,53560973),(10,4403688608087487634),(14,2254762350483178320432),(16,53815435),(17,4330153341290602550),(18,34154295920),(19,11152187264132),(27,18977859579925),(31,32797430405),(43,62232769),(45,17143957909666),(46,32405519937),(55,82580120936326992381459292186283652),(66,3826384948061877388),(69,4295605519330143910),(88,17480564685887),(89,17624998464674),(96,590883084079562764937374233),(98,34288026272),(99,1424229987850131464),(105,1163614713896643995444356),(106,14246713302660),(116,2199422121290404285602),(117,3416185987406860),(118,15965778679912),(121,18969802844676),(123,13078485609101),(124,32797439635),(125,32797444243),(130,9023861774993570),(139,34154326720),(140,64041605),(144,7508592473490566),(145,34279866010),(147,7594461782024988784716934145870908595873783306),(150,24605693060),(151,2236279332768307553418),(156,11153935504516),(158,34279878303),(160,969969704023982874121),(161,3807805670474977388),(164,2217868582376511707269),(168,8390129538383985),(169,17209718551703),(170,34410416268),(174,7894518359997589),(182,14524545833608),(183,8809999899901594),(190,4494253181844139140),(191,8530933203430548),(196,21785031308),(203,4511425016218848388),(204,4476191176408593),(208,131132),(209,13215379258896),(210,55399466),(211,23801446559),(212,59063956),(217,96780885),(218,28641948325),(222,27025808519),(240,539375486465159212846598),(241,16524545202347),(245,17626471431330),(248,62229133),(249,1201680417287233941093518),(250,1144975071891638001931396),(269,6696735056362557),(273,7473476685623472),(288,14523474974780),(334,6204153846069768),(335,3983269733642288),(338,18974239369737),(339,12674429056479793),(363,8776878598490248),(366,13764604793478),(367,8812204303675042),(368,46220940),(369,16383207119519),(370,8386618269196458),(371,1201772814794848763749069),(375,16867739158707),(376,59063948),(378,15971964260999),(379,17143403700278),(385,16314610818701),(395,8811582874796186),(396,16795115006086),(401,16589490047116),(402,4620283118940645393),(406,3482489796298876042),(408,8174891806281741),(414,17625794054821),(416,16243478318732),(417,17072548559968),(418,13491065852421),(420,4492282928547042436),(422,34273574553),(427,13081442861121),(430,9023168515707452),(431,7895339359322128),(432,11495785962116),(435,16378095540334),(436,14317318117436),(438,4620286972874791033),(441,17692631593636),(443,34544637092),(446,34415137956),(447,3947874490261513),(448,26615291015),(450,15721588245),(453,8706857614283400),(454,31726064804),(455,16656065980059),(457,32407125162),(458,17143544235161),(459,4123796355435017),(460,7930598241941132),(465,22279225379337),(467,3537025845611756040),(474,31730786444),(477,2183724728223034897),(479,4494186327206637752),(485,27971654791),(487,31721605260),(491,8777707669268152),(492,14525625879180),(495,8283611404256410),(496,10387169715718693),(497,8389986462291622),(501,8811376984801933),(506,14525625879200),(509,16868815789733),(511,2143629589628822032444),(515,2021522502997254153),(516,22279223282185),(517,66974370),(520,27425325210),(522,16386830994574),(524,16452060026506),(527,2291247550849642032),(528,28398219206206),(529,3753198697269235729),(530,14527773103165),(549,49555227215),(551,41759374),(553,2292092596941778457),(555,2272956331818946997391),(557,17207704499343),(562,2291727616121617023006),(567,24753938420296),(568,17623907653284),(571,63292109),(578,17623907637296),(580,8810413828420644),(587,31718457484),(588,11970670339830292),(590,33483474073),(591,988859808774209089379460),(593,7225763712521),(594,64072388),(595,12665898736261),(596,22076023144991),(597,16243342526526),(598,1035021108756551323142),(599,66971873),(600,27426641056),(601,48470706709),(618,9020278788618789),(620,17686859688076),(621,66952863),(622,16239845513230),(626,9023435857745420),(627,8174891806281740),(629,2039504742944632880),(631,33477200549),(634,7435191311422988),(640,4258725758004138565),(641,16316357224588),(642,31729993868),(644,16248979671144),(645,63292097),(646,4402421490726803541),(647,39622822409),(648,29976777868),(660,28507685469),(663,2374991083310519009472),(664,7223950348455044),(671,7330463116982289),(672,34421688460),(682,25096313392646),(683,11442562909900849),(684,1893767980296974342),(685,2000972076481252356),(687,3699312110344713),(688,14523474974732),(689,28363014187),(692,1324553295656558314924040),(699,8813098596381837),(701,8777707389283993),(702,307551731536508222019152652296),(703,16661580728482),(709,44646509),(713,39608411669),(717,16040144767620),(730,4331774575355463820),(732,16455675234444),(733,2134605751265989569672),(734,16042692272298),(738,4620286972877936761),(739,34405962892),(743,3537026254304737840),(744,32797451417),(745,4619862284085287484),(747,7282046833182427208),(748,4229835351150095),(753,5992632344910860),(754,27433208485),(757,17143691858594),(759,16592446513288),(760,33480335526),(761,17488230298224),(762,17209721459866),(763,3699591016878598),(775,8847939646900386),(776,4476739048717849),(780,9057804894703793),(782,8319478390640688),(784,15487426182797),(792,8531211309390498),(799,4476195072408624),(800,31721608332),(801,27432146573),(803,3948291783413257),(806,16662522611874),(807,20211996839439),(808,17555874498722),(812,5992765333725734),(814,25952346271),(816,16382930536094),(817,13237654830219801),(827,4475987437564430),(831,7330466878224916),(834,8390121213713516),(850,2365551221556785537186),(853,92336737),(855,4277695091506230333),(859,157473952957871225221304610796694),(864,3625975957527812639748),(867,16317441463973),(868,67236595),(870,5639275969274385),(871,5992632344934414),(873,33484819160),(885,8317828317894717),(886,3912690120793609),(887,8776812700734102),(890,124599),(892,9019312978333713),(896,3910830659739146),(897,8988675925962402),(900,3923865512457),(901,15970872646248),(902,8742244375126047),(903,16248979669096),(904,3428939867407022605),(906,31862131341),(910,17557085609119),(911,9024343217132706),(912,15965227896380),(914,16240656587790),(918,33462235798),(922,4257390679756654600),(923,17072550654041),(928,34290130110),(934,3948291783413263),(936,1154438323446968403130929),(937,5232347847177),(938,8175442368204935),(939,33611420826),(944,34426707155),(945,1097585026463819270525060),(946,17626458052237),(947,17207839506586),(964,3910693220522505),(965,11153934196356),(966,9021241693379204),(967,31729996964),(974,32944802978),(975,22349966788692),(977,31730783396),(978,8668436978537604),(981,12597447169156),(987,3912346520799759),(989,3320641684015961113),(993,34273574542),(1009,16661983369890),(1010,16242535645240),(1011,9024410308660360),(1012,14177458265738),(1013,14389802766982),(1019,4638194236647885966),(1021,4475987439157791),(1026,7332188362459784),(1027,3591766132924431),(1035,21783972996),(1036,19320792432145),(1037,8421249657678990),(1040,6202226479495185),(1045,2291077968713463398424),(1046,14934443888775),(1048,4402420800562690086),(1050,3806889842917838980),(1051,4511425017156278916),(1062,31729993888),(1064,65885834),(1065,8319482691899453),(1067,18151609473545),(1068,4620286971789734448),(1070,17143418954444),(1071,2198158574196356041220),(1072,11152456223876),(1073,16241463476272),(1074,8178677567555720),(1075,9293627272469001),(1076,2217796525470205970568),(1080,16455824417484),(1087,27432153765),(1089,17693835089036),(1092,48318105),(1099,34421694634),(1100,2300951271014707333256),(1101,7220789252612),(1102,6697148178529292),(1103,4123796350183945),(1104,8813096582333069),(1105,8670640303837831),(1107,43335813),(1108,4475089784434201),(1110,15973167452222),(1111,65389239),(1114,17556679805090),(1117,18973426985476),(1119,15490524463252),(1120,27961936032),(1123,4476739050552857),(1125,2236405609686440183970),(1126,2310138790039095168142),(1128,25543126158),(1129,62215835),(1130,2272270621386501330052),(1131,8777843493670038),(1132,31721608352),(1134,11153129673862),(1135,8776605868591748),(1136,17144231334553),(1138,33749059746),(1139,8988677133934242),(1140,11154068933764),(1141,1135437817539549638760580),(1142,13837351069831),(1143,31854510220),(1144,31718719628),(1145,9857680237408788),(1146,32274501324),(1147,6696044619921963),(1148,2310174854157525660814),(1149,39219120644),(1150,7327978187137545),(1151,2310066203854308983437),(1152,16661581501090),(1153,4151348977979704474),(1154,62215823),(1155,3428446532183594116),(1157,14522669668412),(1158,5710884772582532),(1159,4259292564583690300),(1160,39222266389),(1161,13491067975685),(1162,31720032396),(1163,66970274),(1168,4277026866274329253),(1169,3912342493732356),(1170,8812891498442402),(1174,34289868450),(1175,31721605280),(1176,27425062925),(1177,8807246152407684),(1178,31720030245),(1179,34404386976),(1180,3753198699685679121),(1181,8262059592213),(1183,8599651058521222),(1184,65357972),(1185,5639276526073873),(1187,67236514),(1188,16799417837709),(1189,4494185083801776788),(1190,16662522088610),(1191,3428446532185695364),(1192,4602484093718705294),(1194,8315216447174694),(1195,6449894028551300),(1196,34421691556),(1197,17144362944674),(1198,8316175002923051),(1199,8811376716356156),(1200,16385488820878),(1201,8316590562007102),(1203,2165851621925595657),(1204,9023997993873980),(1208,17623653402786),(1209,2162383037183860216964),(1210,7614145052117169),(1211,16798873380017),(1212,6694666069637157),(1213,14317302085645),(1214,31730780320),(1218,7223950348458630),(1219,4331774574953845924),(1220,27963511972),(1221,7223948466261124),(1222,4331844943831702155),(1224,2374738423508030272653),(1225,16240652655164),(1227,3537026258465487372),(1230,8315216171399176),(1231,6908254411065357),(1232,11704361560077),(1233,17555875551906),(1234,28366165132),(1238,3068227760606696462),(1239,31721608356),(1252,8385584908786236),(1254,16240656591501),(1255,1135567377268105081327676),(1258,16242537220152),(1264,4257883676526841881),(1265,8315212950173704),(1266,4331844944099613831),(1268,1135567377727223407647884),(1269,2347211256681482207256),(1276,2375008708615719695501),(1285,1163402558148787021877892),(1286,66974385),(1287,17282065591458),(1288,2217074467376317104185),(1289,13078081647246),(1294,66974444),(1295,8812893115620002),(1297,16936190451398),(1302,13237652937797145),(1304,6486453462837380),(1308,17074704208584),(1311,8979726390021638),(1314,15418972514444),(1316,2217904998407647366286),(1317,16245758433340),(1318,6203463698511889),(1322,4476031122216950469),(1323,8315213198680590),(1324,16996028190855),(1325,4440942391348742),(1326,923636248432810920964),(1328,22860087436),(1329,6696735056362556),(1331,6365568709202832921),(1334,16245760018492),(1338,8319478398505021),(1339,8988539693933256),(1342,27689557638),(1343,2199422118674351553584),(1347,1644683983839809834116),(1348,6203463699599377),(1351,7825388850721930),(1353,8050397425685),(1354,42021512),(1355,1201698919413573589488775),(1357,16243344102462),(1361,2291726911609541541952),(1364,34405962916),(1365,31451857036),(1369,4403903365836235324),(1370,26883462793),(1371,8319480277553214),(1383,17480567057563),(1386,8950866227019807),(1387,4331810036352883339),(1388,31720030250),(1389,4476030500246446144),(1391,127729),(1395,17211737089195),(1398,2143358984902933510156),(1401,5992632075450376),(1405,8177094318133820),(1413,9023517237560009),(1414,33612731539),(1415,131285),(1420,16791219279988),(1421,3910212189953540),(1422,7637133183503),(1423,4259573483217147964),(1441,8952248142446655),(1442,67196554),(1444,67196557),(1457,17620552194109),(1459,16242538780728),(1461,6204150624844296),(1467,23666968736),(1468,17131723892360),(1479,8315214024964116),(1480,29980454566),(1483,31730786474),(1486,11703822606860),(1489,4512095377411349124),(1496,290695748516902502054520354),(1497,2180542185645512923780),(1506,11703801635341),(1508,2365369489452211148812),(1509,16246159467044),(1510,17615039827976),(1518,3753902311007864841),(1525,16386434642598),(1526,2021311396764721167),(1527,6204153846063112),(1528,8495820638098096),(1529,6697148178529340),(1531,8315627952437772),(1532,8460565936967821),(1534,17557086395582),(1536,16518351740982),(1537,3982512187776012),(1538,13284484347952),(1539,27013605763588),(1544,3753902727493882410),(1548,4331844944100693134),(1554,4620075868245515337),(1556,34291144351),(1557,8812409389656717),(1565,17555718987830),(1566,3176525670212984852),(1573,17556010027170),(1587,3176172990714884629),(1588,8354669894144648),(1591,4259570457263759884),(1598,42782077291203664175102148686059475076),(1600,2180902050367872728124),(1606,16385488820934),(1609,17139119787144),(1611,4619861461070041143),(1612,3947874892925455),(1613,8952318210418751),(1621,31720030268),(1622,5991119702989832),(1627,16799273928845),(1628,28366165156),(1632,31327619725),(1633,8315282064964668),(1641,1163596267153808178096260),(1646,130809),(1660,4476745495625241),(1671,3418941753926158),(1674,32252420126),(1676,17143959761079),(1677,3537025568188162069),(1679,11153936034447),(1680,3419212731390988),(1682,2217904611379957042318),(1683,34290095759),(1688,34425127584),(1691,5710884773631108),(1692,16386692309158),(1695,65357465),(1702,1163938506494813476048034),(1709,39209683460),(1714,8457458489781791),(1718,40026002959),(1720,2374467466799923413640),(1725,2217651987381932333195),(1726,8317829123176972),(1727,2236405646241301087374),(1773,17486992409137),(1776,600791126498393804704948886),(1777,22990364294),(1779,11547632299446854),(1800,7331840441481777),(1802,16241461891080),(1803,4229835889331718),(1805,67199140),(1814,3807524265697766960),(1815,9023722048032928),(1816,32805066917),(1826,3982503195188236),(1828,2021525327349566985),(1839,64057507),(1840,9056773430403745),(1848,10387650223065160),(1849,7504533933577),(1857,16455824414897),(1858,8317829129468464),(1860,20217231336999),(1863,54342279),(1864,8811376983487629),(1869,8953348996259903),(1872,2111594837799345668),(1876,21782402182),(1882,20150529067541),(1883,2039504472370098224),(1885,8811376976675469),(1893,17624983497892),(1895,31730786341),(1897,31730786468),(1912,4403688677870721585),(1917,63292063),(1918,16931748933298),(1923,8600954447939717),(1982,16317984118961),(2015,17626476150449),(2025,17694254546624),(2027,16240656597028),(2047,4263987174453780),(2054,3595683144928260),(2059,9016965486354957),(2089,65367711),(2093,9293629689696774),(2101,32124518559),(2102,4472889415843353),(2107,1097585026607238968054920),(2110,4476739050561561),(2116,9059389608657079),(2120,17281662946454),(2123,31720032416)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c86e65c9972a173868e04f845230a8c2ea7646f314c85ce1a3943687d808e1b99c3e04f839a3c2a5820c5864215ca3fe40b86f274b84de19f9d2a75280a273aa8521698ff25418fa20a8854a10899751b9c5ce14c868e232a1f6497808e1b9813e0e691d20c58452428a3fe2baa2f6190871ea7383ce164867e1108e2e3c38f0a8918c62149931ea6c848e3379d8d318ce6e50395d254195de5338d55315ddc676c998a2519cf9232c5ce0c286e61a3813e0e68532754a1d221390a2497879615e8a4a1bc84eaa1d47975d3848e5cd46e71a385ce14c86e687d925d1b9c68e1738532190a1f6108807a04f86a61bc84522ba8bfe30a8c260a883f61e5848e7719756774974e73e838613a9bca5f6a84602c8e9a0618ff276fa2c221ba93e76c871e0c2870e75686e6711479704f86f211483f6108a1f630982a201e8bfe1a99d8a7619d627639cee2c1838613a9bba2ec97daa1180b23a681863838ff27609d928b0886e161857275f9c42755870e1b9c072360468f173853246c80ae21c9d8214c91b202b85ce21c868e1169d151a3c53246c85ce02b887274f45cf14c85ce196c65a1a3848a11c9d011a3d78a74c465b5ce9a85173c53247783650f7c14e0078a4a173800a240942d0d9c3667629d461229a950d9c36612897ed0d9dd321249a8d07ece1a232418345ea3b688240df3c386e615b83de07e839e037813a0c1865a19085321bc80ae023804e46985724a4887221d8866056867e0f3879615881823488d02a2d8441060caea2b783ce14c86f21a3866a30d8cd2a2d850a110817e2e5836657489b206095c126cd31e51394661498c7d0d9c53215781824c7940e149836633e455f4df940672295c50f7c6e602b857215b83de18c86e602b856e03786420f78556156808e2d1802e0c586de31683e90f7c0ae31680de1b98b460f7856e02b83161b785323b88e7615789b248e932126cc0ae2198eae15b83160db817221c8876190898e0f489b2a1587fa110933216e49b30f49a711c9c296549455f05c808e0e78fc6245855e1d7a1f654b804d0f7c6e615b80ae03783161b781720238b460e785323488d0231583de1c98992263a756318855e87d9a721b0850d0f7cc56261891a24593fe01383de31847271b9856e02b80de0c586de219839e87d87d635c872631840df1b9856e03791a60c745cf217886a40a8bea0029b3d037c9b202b8c5a1b98f0a3b88f0215b8b4614c83221ba831e07e80420e783aa43092e61588ade4cc80de0f384421738505388ce225f949b31b9856e26c513b02789de8dba20a0438bf63b14e23388913900fc56200f884d1b9c5321b99442512ce7e1e754431b98e7e50d86ee14c967650fdda64e6471f07e871e93e856150dc5321b98e7e49746e71bb86e639d943687d86e550dd73e1b9853212095cd50bc13e91a46e71b9942d50cd96e1e7542f14c935e1e7813e769967687483824288aea9e4867e1f586f14f9d4fe4f98ce6337a0c54f9d3e683048af29b88ad004cd6200453572c39355502c37e7eb53ff26089166a653ef82a87ba6884af70fd850118fc63e2bd53eb20d89454f9cce283353e331980ad4f3c9264df4267099a4e54ebcbf68d945f301580f909bc26e84485f14e9d3a66e8848e6d953a7124848a825536714693664d796761e7939b04fa1d24e4d0a21f5536776797954d5c7ba2d88eee2ee533f2cf8e7e0f5916a7df533b142a21214045fb26285f9352c536352533302f80c6140a3fe144532f0d19da94cac622158530b7c6846a6d842d319382d110dc43653151137c899ca1ee9f250b4d1120b447eb11998990dcc526148936d0b4c22a0dc89ee29a83220c582d296882ca25387e94bcc3920e6935d4b1dd7a768849a73352bb5369d0a123847e79752af3a38e864a68f214a9c1aa9a9804d089d30a29882260c852a33b7a7b549ed33e4cb523715c856e45951ff0bb92ad459ea1e3a343470d1938d44addb677399922519cfd420cd5a88791fd39ad33a39a849a11999d141fcd4634c8a09413c37e530503f40fa079412c22a0c7503f79884966e450133518a813f0d8c65e8849a6484fb37049be66569ce67024eb73ad8515321c86e3214ba72e9a0953ebde4e814849a83449ab87d86a20589e4e26aa051342d3923424f534b18f52128849a6a94f534bc9e213d3d39a16645fb5e185fa0584f373cd8f4e11e84a27bb4f4f6b784764ae4f377bd9b4211ca00d3bbc7ba448912a41e8f66204816a4334eeb2c38b0a2c1a0e53b9e07e251a05d393c4c248a4def0179245379df8a6769f922519e892b0d31e09282524cc44832b0848212284965da4cb73098c0e4d74c9731085e1091d25a3a341a3091869e3978a723a38c369da8c723a092a22618de637b81a2292943e9d24ae30bba74207b831526fc0be01347ff28e87eb451902d1eccda272f928d18ec10640b42db3bf928d0a1c53210487b210382da1ec87ea105808e0e4830e1ff828611d834a12d813e12f9069) (ReplayFast.packedGroup 6 0x52e8fe21e887ba3e9a05e01b891e5894c1378ca07e2c49a0e0178af270540677059e326d6879e48aa0723048ca26838d4202981c2019812a12d9eaa380a8622238ffe3d980fe1e888fa20d8f11328c79e10b8c1348a879e12d9e3281f8b126d680662bcd2467aa4aeb81f86fe817886e0ec4ac3161a0912adc0aa2ad43b3039a07e0ec8b621bfa1b6110a05e4008c9243987a215f8bb62c2a0911dbc7a21ee876e817468748ea091172c5861728e7e9f545cb2cf85ca1a18a8b0628c6d1a1ce7a16188660c3942d17dd6fe65c9855172ce7e319808a1618f190f9c9864ff4207341820623d432b5239592565923e4fe42cf14d8ae63298ca20f98509062c15a2b28ada2bc8aea3048c523038c1631680ae35785f63b082e228e8a2e0bb82f20c2a4ae01e808e0b3a19e4af851a4a0832a062868602b85c91a1c3ca188a89a87aa205172c56264d859639f9da90cad52a60c817e1a18a522a29a4243ba1c20ca8e063c8932d0cacac20ca93350b3cc5a17d8ec20c290ea25d8a3a28b8c1292b807a0b3899a267808e35780ae3058c0e3068c522b68aca17284d2131928260c9bc2062843e188959d172c2ee38f818a881959e39fa89a172859543acec228e8a2e3048c5a92b808e0c285f63578c1a5bb8c5a02b8c163038c52134983220a818a23e959e43a9bb14afcc1a17d8c5a2584ec317d83160228c123058eae3578c5a3038c1a314a8f6615817a9478bea260834a45fa16a595997223e8ec246b84665e7975e5b4a8623fc85b26b651af5de98a25b698be58e97b13b0c406100880517dcd5e31680ae3058c0e3068c523048af20c18022a3d8eae3568bea0d2965645f8ec217d98322a797a211998c517dd9722608986262830e20c84d2132880610a85f6a3e4ec365c89820c3890623e9cc220a84d23b08986262a4c264d98d945fc9823038606002949118bc30a0c3862d43ac622a264f771168f7542fdc3e6339d2d357cc5a02b8c1630485d24af8c1231680ae42f85d2357808e28ea4ad357cc1a356828635750bf43a8c5a3148c123058aca02b8c1a1748e5642f932224484660d250eb3168c1230580ae30685d262988c31f5918122dc8c222e88b625d83062a950bf0c191813e7c98e58692c9395de6281e84667d24e3f0df96ed1c9d4ae6fd472335e8e3e7e4872202387267c3846281f8e56947830e2529c1272881ca4f34e5721ca06d1c9c08e8b0830e20d87267284e3f0fb8e3e0c39ea642fa0863959c1202a806272889260858f9e3cca8620eda08216a84d681150bf16185727288e127fb4e5702a808e134a51e81188360c385aa728829654983b68218ff215ca1ee1519fed38fc2960c39ca11bac6ea1734e0b14d9431375c3925cf4d934e6925d2dcc5361e74a2734f8a81272c3422729f5e1289b01272c47227249bf4728e8d248d02a9b0483301e813626f42a729d82ee0a9435721688310a9c2a60d5490b0709be1224c97a96d47a77269c567289ce672946b77149c761199ca91a5e0067dd845a7bc46374e98909184c48a6e642a35258dd612884766bb428f5ee99a9063cb362da40cb0e08b71030cc5a3648da238f403317392fa87d818e12e8032106925d00cc07a04fa9a64be85ce06384ba0e08bfe8ffa1f60e691d203180a220d925e10882a200c9d8a73b9d867638b06256403301e813e4be83160e0a1f6173818e12e925e8ff84220a88bfe2ba839a47480c6028803242f80ca030859e169959e158947e75740c3a69807a04f839a4be91d2031831687d85ce06384ba0328382497a3fe10882a22ff82e202f80a220d80c2353886e0ed8ff23fe9002442905243990ea0a39d3a7518b1a313428f41e83861ad848e18586125d2975276c9c466f29dc67748e0a274870e2c380720a38b622ed8e9a322908e1d287a62248e562488a25032dcfa1239ce9030e9a601e813e0e692fa474831687d85ce06384ba497810e8ff84220a88a2e18d80ca030940e541869645f89028448f2246b976545fc31687d8a2e28e839a01e91d2173917e5d98a924518de255c860e57750bf74b848e75c418f01e813ea6983160e08bfe0e691d28ffa1f60b880be03180a29c8815a0399332104842614d842e50d886e0634ab301d91f5063d2c63f290be1aa944e6eb9cde7359cda72e8cda3a68ab252f818e4e5544f1269db273e9bca58e9dd142fdd8a732922642f543787d90994bee1f604f830a50d8412a6990a24be971aa4f909950de1f65cc925e161a1f60c2879604fa52e547542fa20a9da5c5972611f97351e5c7965c9523b7e784926d851a7122994d3c3c48e12899393a8d6de12396e5386d6661239645360d90e12398ad33ed8ea12398a1338cd3a2404c7f7b484767e346f3123847671946e71bc86e530bc45a67449cf71c845a72148cb232848e11d9ed1232e06e3399f8d1c7df9681f8ce2823403b00e86f27788ea258f46e74c186e67f646f34c1848e1169f591b9c4767b7468f7b484726c6466319889cd173c6f2)) (q (ReplayFast.packedGroup 6 0x7e5816e70581ca683800e82380ca108a07ea51a0963458066149851e0fd9eaaa119002439800224195ee1e893022ef400303280567e5816e70581ca6838066003a08e81ca9468258d160fd9eaa149842281f81c66d6883621ba05e2c38bb20008dfe1e894ee3c840cb015800e823935e32d80c905bc00e82384f2003a08ea51a0728258d169c588b205f80660159f9662d98ba320852614795d257c833652f9a2a0bb940ea4f8cee3ac960904acc9e80340670159f96003a08e149806613c8c82762a072003a08e22c8136098835e825a81e34586ea683940e328a00d019c0567e598b662e9c1607281c66839d8a6d6a0961b793664e68af5015c056003a08e0199a0e1048e4d019c0566d6800e82381c21369c15015c12a7aa800e82384c27c49d8a0199a0e02a818e803819a105808e81f816e2d8a51e705830e8729ca63ff805a0a58f6604087a21ee8055066c066683818e04a9eaa803800e8239e3210f805e13584da8129c1616aa85a81c8ff26608fde2bc418f10a8066683840e78c805e04a9eaa44da07d05bc066683812a7aa88363b9886e81c4067003a08e019a09681c80e6762815a04a9eaa146800e82384da2a781de705842e3e48f9a104a07e43e916278c8cf264ca7fe574412b00384ce8234067346a095003c00e81c4057324a05d003c0660159eaa0fea07e0869a0e1db9f9600381ca70581ce6d68d0e03e883681788122c387ba2ab40570869a0e1db9f9600381ce6d681ca7058066762a8863fc8fa241e8d0e03e830e20da05e7298ee6594841e824a00e15c854a7fc400f04a936e1db9f96148876e7e5800e80386b28129d8aa51a09604a821a68380660158d3a0fe9eaaa2180aa3ff8f6605b9b5a17c828a18098020df416f003a00e762821a68399820c3a05e72980620a58ab5015c76e7e5800e80386b2812821a683a07e11084f67058dda817868221b8432111400f0869a0e1db806631c841e0fca07e1c79eaa1bfa8868178ff23ff8f723e88f662ba83b26d6883615e8056433816e72987a2003a20a247821104add8a098821a683876e7e580660d7a0961baa00e04a818e06681ce6d6813603e8d0e328a05e20d940e34e88d681f81be0288bed066c18e04aa0961baa00e09886a60869a0e1db9f964c7880e0a59eaa72984e20c38c81063c12a0dda0961baa00e1b782620869a0e1db9f96019839231c98b662e8cd61c785262ce931e0a59ca602585860c0830e320821e08f856e0fe814a6f1818e179a1d24b280ce1f787ee90e8bda35b412b1db9f960dda0961b786ea80382621a9821a683806631c9c16072931e0a59ca6161830e8249b5a04a852e1c783fa144412b04a821a683876e7e581ca029a09640990224498f623de854e42b819a81f87a22238ce1098c36e173a095086c0660e4876e1518c8216988320208abe93c826231c84221c78ab204d80be62d98ba343902e0868a6241ba8ba0b0a81e22b85062358ebe0124abf1db8c7201984221c7a07e2ac9eaa169854632087a21f8a05e2c3800220d8d0d2acc3f601945a71db854601995160fd9ea9151c0661db9f96108a07e2d7841a0fda00e7aa854670585a6824854e4478f32a1f9985169c066108a07e106a00e0fd9eaa2d7858672985727fc9d121698b25151c066a118ff2400a1ee439854e824858672985727fc85a6151476f019876e1049a0d1dbdd8a0198ac212d9eaa105a07e304a05e321809e2d49b5a2ac876e2af4ab32b08c128178c866d684b67aa883612f8ab12afc4be2af81c27054c130198ac2105a07e12d9eaa4fa80662b08532105a07e1ee8b0e10384b67aa8b660e48c723bd9b5a4d58eee37f963e2eda096a51a0923359cc223f8f222d384be12e878620a916aa614ac3019840e10484160fba00e683a07e7aa8e4202aa8863ff90023d990e63048d068178b0e1ee8bba82d963e2b09ca5341c0660278b52446876e82d823e7294c130199f121049a0e0fb9eaaa218ff216c841630288363b9886e6d6812e1134ab33c49c15102c296186406762e98b6019935e1e7939a762406f138935d019de3201b9a0e017a07201984ca12f9eaa48aa8863fc8fde2bc80fb21b8092947406f01b842e81f406f0198426803a07278c84d2100a04a12f9eaa48aa23604d807a05e8ff221b8fde2aca05d019e072705806e7e58c1268381ca78c805e02980664d7840a0a280fa3d78fde3218af36ada05d102dc1601b9f963049a0e0729e3201780664d7931e321a05e2ca8ca2803840a2bc4ca30a59ca60c39d89102c06e7e59c163049a0e019935e321a05e376840a81f4c1381c806601e806e30480c64d7813e4bc98b662e902e5974c13019806e4d79c1678c9eaa321963a817406f81c806e68380667059e3210ba07e1008b127aa8ca25af8fd63044ca37059eaa0199e3221b8c133dba05d01bc0e60199a0e705a07278c805e01b84066609eaa58da05d01bde3270580666839d8a0c39ca681c805e029a07e2c48c120ffa00e0a583a6) (ReplayFast.packedGroup 6 0x2619399151d80a627989a124939a6d2452f6d5849230e43eb7e8a02e6d9439f46296850e5d1ca0d18d963a1437b0e4858615c99a50d1d1ca3f18e89036c6de17340c303086ee4ac8346091837a0c3858a166830605d8172030973e316886639ea21e58699721b580d90dee12e03085ce0d1a9ca09181765cf867e5189d960c28e7a0d4a21d0d1c0c20d186ea1b895510d1c6ea49b424703085329ba40c309180e2368837a72f8346030437b19480e10d1d73e0d183ea0918e760388efe368859a08a837a46182ee413437b95a83470388da20918c6a316973e219834639d865216687aea76434719487b10b7e06e7cf846679641f768a9aca541411b2f18d9e11c9359038c24603881f604683460b7904d0d1c3ea0918e765cf82ee461a569046c0e214b81f60918e7639f8c6a316886604688720d191810b7c22a0b743470c3837e0b7c64ea26411b3c8973e1a782ee4c882de0c3811907de7a60d181f50d4cac60d243473978e8609188762198c5a5cf883655486fa4cf81761f5a9da9288396518842610a912907dc1f6091a7a60388c6a316973e55486fa587817205d89aa18887124b984d20d18e7a615a21e162903a40b85de17585da0de879a269870227f434718887124b9961e3a19cbe166858e4b8804e3d5822a176837a1e689fe84841f7091a7a621d973e20d95521be834639e817607d84260ff842a0d483429ef9f3a7a1894667541f77659cbe07d91fd0d4d55210983fe10a83429ef84667959dde25199b1038c0e29e980e2091887239540e30918e760d480e1046c98a2618a3a65c811a13690350d4c3521788872219862d038c5460918e7639f8c6a316852e5cf80e221c88660e793222bb8eae65c8aa60c3811b166811a10a83fe4ff439f09180e2219887239d973e28e88c1038cede10d85460fa839e0918e7639f8c5a5cf83ca1889cbe166858e16f80e2145c826a8a40e337da6ea14584d21759d521e680e210ba501145c5161f281bd151c39e3b7824639f8c5a14b8cd22b98b862df8b6e151a6ea135854e2098436188a4c27838f55153c5463b783ea0918e7639f973e2928436188859a0c094c1151cede14b839e0918c5a3348b7e2e18ade39d973e219961a151898a65c834a135a4c205885621fa85f9151d73e091886639d961a3b7852e3168cd22b78e7e61583b3166932a165439f0e7881e0918e7639f973e0ec961a151a19213685f6046817606a45475cf881e39d897626087d641143b3234881e3b7a6ea13684d622f899e266a4c210d439f234881e0918e7622da569091d22a4d7839e20785464a888d209183b215392c264684d2267899a255830e9309935153d35e13684d622f8956267899a9308161151c52e4ac839e153881e3c88e5e3d1922a5cf85450e7c39e153cda215345573688652829a791153d22a1948f4d0e7d2b214b839e3c88e5e84b8f4648a973e3c7885a1f5439f4ac839e84b45471f5a12d14bcc660af44f727c8bd2886443705886a210d44e70b486663c84447a00a7d23c843f305c817669b43eb0d2921611c89e90f6c79251143b3234836283585c50e7ca6a2a78f1e95a8e7621983060cd90810d1c2ee887433754c89110b1c9f6047878a4808805074c2f624a411b0e78595036cd6a1588dae15a92e500dc11a00d85be07497d61e689a60368b910b0d16a3a041b306c91ce1cf42bf14d935d098c11a2bf4247234881e4649046136a535086c3960f68f39084c3e629241c711c9791066db8611c9f39065df5211c9b99063dfce1169f49003ca1606392a2003418f063800f4db9df602e88ee29e95be003418f77d8caa32b934614d8cc105bc0b252d412b29c91423b440cb6b3847a79f4067a518001003d3ba56a934d000e0960198f02019a09617386de0d786ea8038002098931e14c800e4d78c820c3808e729829668383f6140a51e04da4f281c88cea07400f000806682585ce0d786de81286ea80385327e5800e8238c2613c84e67059eaa02c85aaa168ffe3e0936604a80ca0658126114412b4ec93621af85e6155855a0ea83ae15b80420fa40cb003a08e01984f2705a09617386de81286a61baa00e1399eaa16aa85a3fe90520058615019dd8a000936e01992f2825800e82380ca3ac8245032c0024e080667e58522032a096000800e823816e4c7812a68a416f0199f964bc800e82398b662e828a0df82ee85f818e05b9bb5063c00e82398b662e828a0df82ee85f80667e585224bca096454818e17b8f21063c00e823816f3298f3a3828e8e0eb91c9032c00e823a0960c9837e032a04a3ae80667e58372012800e823a09604acd1681c40cb0c9837e0199f96000800e82380ca04a936e1ac86768038cae0ae82be0b185b64da40cb00080c904ad36e148867661d93b5019c002003a08e135a04a01983260df83264db8346a3fa8ed032c66e4db4067003a08e1369c161309f1204c84ce7aa80b2000900e0658b623dfa07e3ca842a04a405796787de973400381c8056))) (q (q (ReplayFast.packedGroup 6 0x13b958617b85fe0b4958a27e828a26b8a4e900832a53c822a4a540b73689cbe02d45f300e85ee0b2837e52393fa836915e53c45ef0b2959209980ba0d882d217385df0b2948e30893f9176c462019432b0ca958a0b493f90cac2ca29e826636895910b2c03a557426700e8e9637f82663358f2256285da5238016175867676a832a08aa78a89486a24bf8a429a089765fca6c5099c5da5238e960ca804a176958a0058e969e2a2520bd864e253a6ba00ea2528e782f60bc822a9e2894e96882ca14d86ae09986a2505857249745db54f8329175ccd6717432b37f8e96562832a0bb958a27092524fe9372175867253c87128f791fe05f82368d0851e687957d175c60e91ba021075d5821a68f8605f8ef231c958a4dc93fa225852a07584a233c45cf14785224e845cb2279a3ea2e45c72629da612f875916fdaaa04f800a3d145bb180883d092c24a9caa5ed16dca9e686458f7539a3670f458b680883a64f456b01e80821e7455b1e783824d745337af87ba7ae450f7e881ce6d945070bb920d140d02e54344ef19d89521b1439f0a59d320c39c7d07edc7e80e81ea15c9f6103fd35e32099da029817e03f949a0c39c7e80ea0b615f9f6d015c1fa01580650ddc2a23518c810dbc0aa2fb434f0d3944a9f5434f0d3910600e834e36c83aa15f85d22d385c239f8e721daa1d2292888622087721f787e211083ce40b434f00e85d2161834e2e3435f5b198c50d3ca0618d42bf00e83920e680e10acc2b20c742ab6e79b2612386850a7c5aa1689e9106dc50214181b633440df019a08a336a09d036ce7a292403b037803a036853286a40df037a5e503cdad26509b6a2519b6d037c5ce0dd8039000c8fe00040af1228492019403f1e7935e7699676364403b14c86420d3835e00f8f0200e93824e28043005933500ec64200e834e0d7836e4f880ae010855a574404300f8f02190834e0db803a0378e7e164823e39b830e3b88e76036835e02b86a614980420e78a8e03c94a24ef94ce462850d010d6aa388982e573403f00e803e87d80ae21c818e0d0403f0d08b8e00e80ae0aa8b460e4839619086f613b8c5a2b783aa4f8a1d2587834e2138d8a47592021e2a75636d84de11080e601085ca3a18e52080867e00fa7c61ec836e39b866a0d78c36318a0360a782be6ea848a7f8429f26c829e553a66a42c429f094860a0a794e64ec903258842bf2a390ee43da2623ed8e9e0af992e3838ad251a42ab0aa85329ba944255442ab14c803a02b884e01085ca0aa86ea037858d0aac03a87d82a9152c54a0199c6a1189c7d157deee1189f6d156d40e527882e4e1454f1538c2e679454f11d848e670454b1bc89cd144cf0e679450f542801651b42bf556801652142570ea917a08f90c1000c00207ec1fa4bd9b5107ec4a26be400300080577f1848a6e3403b00ea8729ee85324bc854e1ba85ce036836e0d7850e0158a3628a8e522918e6639c8e62428939a0c7943200b96ce0af820215b823e4628e6e0eba6e647283d21f18c723078b9a2e0844284880e616e87f21f9a4962948a862be9b3243b8016168a2629269485015c50e15385ce0d78f0a03686ea14c92f29eea8721a98e8e36582561e7876a5b385a616185720ea8a2e053902e46284528ff80a24cc83ce2b68442144a1b237e80ce1e880561f481fa8469b320969a7a72784a272c425b152a8da82d42573a3a246143854e173835e0db8f0a03686ea14ca7baa1c803a05683820c1830e3099442096855a0f3851205f855e293a12a43ba1c231898064c79336a6d8255156c13e874808e15ca3229729619143c5324d7855a3a3857215385ce320830e0c1808e5cb835e0db8f0a03686ea4bca7baa1c803a1a9856a14385020fe83ce2e18f3a32fa17e26581fe013817207e88fe23298fd15ad35e15c918a8918e6e320815a5cb817e04d8d0e1d781bea0780d211085062e58b7a31c855e8618a4e84a90fa8d88c6275b8cea118848e5fa455b14c935e0eb8c8215385ce0d780da1ba92f239991ca2de83d21109a721408ccaa0c454f14c8547153912d00ec03aa1c95d50d3c5ce1c142bf0368546162856900ec34e0af853244b86ea0368cba3b883ae54d83925a1839e0f28dea15c85063a38c1e00e42bf14c82be153d69218d42bf0d385321ba85ce0368cba15382be15685450afc6ea14c8cba036834e0af95d216d85be162855b03686ea15645bf7bf9b2116dc6ea14c8cba036834e128856a156cee248d839d153c5321ba8cba03685ce874834e37f82be57483820968ada3098c2a04a96863a385464f9a146a1b800a75d434f5cf871a0d3853215385cd0d3c71a5cf834e19085590d3c71a5cf84ba16d861e1b8834e2a08fae3b2968516dc4baa728a823f09399169e8363a342bf0af8f0a0e48e928f18d96165cd4a2f38209162c4a21229fa915adb4a6c4848e6dc42bf5cf82be14c85ce153935d0afc2be14d88e1156c706153d43e1e745471518065096c08e04f825a3d29722) (ReplayFast.packedGroup 6 0x7ee42b320095f601f427f2f38afd060cfbe060426b6ef81c26a442371ee807d010c04e0eaa8f9005c26a40b92660ac8319003c00e00599ba4e24017471800e37f86c64e0801684aa7fe09f937d005c0164d4800e471804237a8e5e8e998964968c6a3a3404343ea362005935200391c648b93861938e5e87c9375005c00e471922e4e1864e005931e37f86c64e0860e2748e5e3718552094a2ea4cd807e91e937e84a8a4e36a90f67ff80e642a82024a2945a1a08d7a2e58e8ea6389b69eb4017010938a0b4938200382364d4869a4cd8016471826508dc64e0b49382010938a154953e4cd40434718816003c0424e28da21949cbe250937e56f938e003864e4e0938626b8a4e84a90ee43d909e08d93369008ff613f91564d48c7205f937a378a23e068807e25d877a1e4a7f268c91ca2e5924a6f3937508dd38e010938a250937e003938219395be4e18da254f931e0b682364d442db26b85b9010d1c60b682fa4c7953e01082650bed38e19382da00382fa4dfa12a43d90aa4718dbe48f88a6331a3b24cd935235e8b960bb871200a42fb8ab823e08ba47a36c894a1a0832a38a90da38242db003938109fe47a01f423709f82ee18a9cbe37882fa8f782368d086823438599003d38e0d882d24c7800e4e1864e0b6915e67c93890b6c64e0b4931e0d885224e291c60b6452346393510d8c5220d89335148c5228b89335148c64e4e3a2224e282d24c7800e4e19352148a0f91cac57e15e91651b1c23a19386c600385224e146c719a800e19393860b4931e4e2860e27492a230d895e35e8ede6a286c636d906685ea362a03471f13c84da9ba471b08a821e3c5837d1c1c90e28c8a3a0029b3e0c68a9e47544e727987f900ec03a13942bb00e82b90b3c03a0b3444700e844507dc03a07d40e300e80e110dc03a10d46ff00e8e3d1bec03a4eb426f00e826d1bdc03a502437300e83711bcc03a4ce45fb00e85f91bbc03a4ab46eb00e904d1b8c03a48746df00e954508bc03a08b46d700e98f91afc03a64d46b300e95b5058c03a05846a700e93f51a8c03a508469f00e90551a1c03a567468300e948919fc03a74d467700e8a5d19cc03a7e9466f00ea241199c03a4b6465f00e92d5195c03a4b7437f00e837d193c03a4db464700e95f1190c03a57e463b00e942918dc03a55d462f00e9561187c03a3c8460b00e94bd180c03a1a845f300e960517bc03a57f45df00e960914ec03a55c44575f7853a667845667145d75b587ba49e432b31985360ca8a4604ea59e1e788ea2d4809e891877104ec32a04e886e0248536291830646ca3fe35397e28918b35174c30646c432b3198329173c03a0f585d240a43775f5a2190cac03a17385d623a832a0f585d22148a4a177a20a2d48d4634e8d160dd83924728e728ab90a20f4956a11097d615ea2a5177c53618d45d70ca917216985cf0ca8b7114ac9f246f432b14a8b520e4832a1738bce47245cf14d852a2d483920ca887621b8d4e32991c914ac32a21d85364d784ef04f90a10cac876218886e0248eae0ca8982246890e0f58f460e6813e382804e966810e9d743d7243800a882432b2188a4a0bac03a17442e7191a5690b2cd6635c859109ec03a05886a254d424f3538e7e354423b25792a23b78b3e0f541a73ce8165068da4a23140bb62583ae9e4407f01f958e494922e069407f494823a01f953e523407f06999ba08e948e0b2807e0d8958a0bb80ba14881a656493fa270a11643d90aa97481a101fc07e8598ae102ec0ba53c423b4dc81a6093827a562823a4fe427b0b2827a19b89365608776069865e564427b09381a602e93de48c823a56288165488016099e25254a99fa18e424f06999ba56482ca14a80ba99894f1075c18a9fa41a701f959502ec07e565803a92980ba069828a0df81d6564865e3b585d5075e4a602e948e929958a2708e5e4dc8a8e435a3a643b958231c9095069e8fe4fe40bb4dc82ca14a8cd609e89023e18ef213681d67e3407f0ca807e562a22256480ba335807e562832a0b282d217c93fa177a0fa17340bb01f958a0b280ba563407f00e85ee3358e9608b81a617b807e27182ca0ca924e49595865238a4e84a86761cd873a5dc8ff668e90ee43c91b63a78c7631e82e20b982ea13f8bc2372824e0c541a717b826601f89c60b2832a0bba7420c5808a080821e84590ee43d8fb6479925253c8ae2378862a19a81a613b42670b28a7a099959117bc2ca29e826656495be563407f4fe807e0b28a7a099832a3a5804a54f85ee19d959200e8efa69f872a2d245ef54f82ca29e8266484893a532407f17b82ca29e82660ca93fa54f9212532a542396a2529e286562918da201f926517bd3fa0b28cd629e82660ca85ee5618a4e26b9592900a27653c45ef00e8e9608b45bb14885b9173e51253c432b17b95be0b285ce0ca45f70f6890117cc5ce0b244ef21095810cac2ca0ca8362562835a17b93fa271a0a616e94f10cac5ee25082ca17c82d2562948e)) (q (ReplayFast.packedGroup 6 0x5499c7d121c51e14985ed073ca9ea5281ce6a3445f00382524108c82052834e115d0a23a34253115800e410825232080ee14384e218a8d3a14b445700390420948c8205290a21e7862a170968a16991e20bc8a9e23f83aa06a42530039042094920a9ba425300380ee09482af60981ce5a74253003862a2d190e203b90420ab8a220948c6e1158e7e356848614981ce1179a8e3bfa5760ce804a0df44870039b0e05a9262718830245e8a1a566445f003851e14981ce6a38a9e1ac44570ab8b8d096dc7e7d8825a7db443b147852617c425303b825218a42af003862a03ba7ee094cd2e14340ef41099da64f8492117806648299c503ac86a3498d2e10e406f0ac806e03a964659280ee21c806670a846267181e304f965e4e6821503bc0ee04dc06670a84623bd99c503bc18a31ba1f62d1845501bc2b201b96465929a1a0888d2e0199c2a118808e671813e138949a0c190a241b406f0ac81ca0d0822234b8066121846203b8136343806d04dc8ea13886ae01f40ef7029c121c99bd61ee8ef623a807d03ac342072852614782b21a486ba21c885a03a87265268ea25b6873503ac1360ac851e14983421a486ba2168872199817603a867216e8e72586804e1b0a9be15f844103ac2b214785261ae887201995d219981ca03a807e24080f61c481aa503830e5bc40eb04d8a5a197865619988ce27c85ae191a9c21de92caa1381e20c9a0a668a9506503825203b80ea84589c643b82ae228889a3008a0e20690de3d08dce374914a32246bb44c86b11a4c2b22a7949a1c4807e2398d0e9db8961181c00e7e89a1a70d81ca3439c1d10ec8ea1ae807d083c43a088860608384d6130876e05c886e0a1808e13a840e0e487762918e7239799561a48a9e16e420f181822210e828602384ea019840e1d2820d1a4d20e64086920584777216808e13a82ea1f599551dbc28602383925af902e1db82ea41b476f023a2c20a184ea39c99562a7830e16e90da45e913113ac872a3d84e91d2c6a621b873b324917a440a1d9083c08e0e4822262c9a0a7a9a08280280aaa219d863fc8ffe2a783060c38fa23d9906e728a0b628f805a0a5820e1e8983207893ca4c5460710e808e103828600384d2136860694780fa12f806620d885a6408c4630f86a662c9a0a7a9a082802a05a02a8e42a2185aa1c380623fc8ffa0f0907a41487421d280f61868d7e387956639c87d51a9ccda6849eae739a06110ec22210e800e149873a1a984411cfd1322d385b91cec08e003852694780fa20d8de51a9c08e609982a003949a2a7830641b8a3e1a990fe60c91324fc861d1a9c83621b8de5176ce5e01245231489f9a339a081088c22235185da34b803d176c22217688ee2a788f201f8c921c445db14b822217686a621b88ea01f871365e9d861ee9d7d176c52e0888d461a9886e23a807e176824b676824a7e445db0888d1614b86a621b88ea01f84fe0d8885a20d8d2e33585da1c4964659299c61cdc13e4e447130198c02a218ff244286ae1b198b262b93991b1cb0631346af7c387ba7c145db0888d2e17646a714b808e0888d2e0198d163518cd63bd86a61e8864e1ab8cb27a246af1ab9f927e68b0672446af118800e072a51e6fa46a701f8c9223d836213f888e3008c8e193d9da11899c514bc22234b8d4601986a601f84920038d4634b806614b87ba1ab81ce1939b4d1abdf8a193c32a19346a7019852e2c18cd61e8800e1a98b622ed911e3cca1b6124d9da124993d1a9d9b67a281ce6b3469b0d689f6a7081bd193c79e0dad17a0da844118ee8e6292422314d82b20038a7e18a809204d863a0f883922d48d4e1938c9245e89da2028ec6267878e0bc822207f927e35a8c99193c32a0ac463b14d843918ada0647e9f8d183c97a266aa0d182dd0e0c39c69177ca9a6b845bb1878e5e3a3458f09c92660df4553260890e59587f913ace7692b43cf0c3830621c8d2e2a7a54e5958e7e96e43c734883c50b8dca28168926821424b1ee9f89085d14e4bc82e228e8a2e2908a460bd82ee0bc902e8ff84524a98ada54a855210782160f383226608182003a4ae0ca913a49c94aa13a9d3e1ab85260dc85ee191860a5748a4e092421708583cf0c28365085c2f6154841e45392f240b83ce028a3fe16e90be73a9d3a70f9976752a8520188ff23e891760859d2a15c858d174de8a7e6a8523fc8fa245d82167d8857280e45bb154841e54a85ba01f8bf20dca9b212385dd0dcc37250345bb154841e54a85baa6c800e14786a516ed2f24538a3a28b8a4229182ee0bc82f68ff92a61148aca2b6952a154841e16e8e961e88322123800e92b8372366887a13aa51a2fe890219fa04269845bb1e8832216e848e17445df7589c420a59979174c00e92b85261478d9a21e84ea9468bfa5fe85dd16ec322a6c800e92b8526147940e9b38639154d14e4bc902e0f3844215fa39d148ccde3369f9113fda1281887ba820436366d9e9e1ee9ea50bec5d232042db7e28b9e) (ReplayFast.packedGroup 6 0x12f92860918a9e6d941fb00381c20b581f90bfca9e2a042d70118182016800e12f92860918a9e70741fb006806611e804606095b20a88a9e2724047060805a0068066011922a4f183ee10385360328f3607e858615c971e3849ee611e9b2d011c05a14d8182016800e00680660d084b612e84c212f82460b5804607080a66d79ace05b8c463369b561058dee6a8416f300816e3a68e96223861e2408dfe2fd9c2e6d54047060805a006806626e9c1a701840e10581fa700804670442d7060805a006806664f9a1267f849e667840e10581fa67d9a0a011c5720a78cda0114247681820a7034183006805a024824614d886221b81820da839e0bf83fa0d081720c383063ab80c213084b612e84be41a82a604a87d60df899600e82d50fec2fe29a8f1e04f84b612f906a1f5439f13b824606080c10dac24621b9d810bfc39a3758f461f542bf94582be092c24a2f691c9092ca9a88691c9060c24621b886201683921058b520ba8342060824a9458a9a88691ca0b2c2861f5424b0608342091886e02482ea2d4805a0fb84160a1839214d886207e8da2224805a1878e7236598965869aaa3a084d204d41830168536882818236c81f9060e20a0d0824621b824a06042af3ac8eb5092ca9a8cf42470168246103843245e4247024817a050a51e8b0805a006806639a99563c7830e903893e28487a22c185360918a9e23f98321338cce4aa861e2d8a1b637f9ce1091c0928b0801a4ac41fb006805a076ce920278b5210384163a38e5e399861e14a877d046db5e1279e3503ace3610f40b719480b5038e4aa08fa2ae1a0401b016801a0468e5e03884da1348ed225ea33d038c11a397805a03f941a29c800e038801a03a9286076876203081fa0af902e0fb905a8cf41db3978a722438b427418ace31ba3a635683020bf411b03f822e00640e300680fe2d0805a0e68c1a12e84c20b0822d006cb42006a20a1dc8766007884e030405379f846a6b3401b03f80ea2d0805a1e880e221a87de47a8ad631ba1fa9b0a6da45e81da4728c1648595e6006801e0148246292824a6a8800e070811a73284ca0ce9dd606fa1b602a88da3ff837e3d9828a040424b87e90e20929a76016a1fa07695e631b8c1643882821329ace86d8ff29e98fde39f92224c2428300398324a1825b2a7a7a5092c6ce0768b5e57987a2016934211a824a7c68e7e9e9424b11a8b124888fda3fa8f324398bba3839eee0ffa1b679f42475a897ea11a9781082c1c26d44137013905a83b40e304d820a0bd884e0bc875201680e213380c20e4902e4b292421369059082c34239d80ea01685ce20d87a203084be082902a591969e3a996d9082c7a259296a23a996dd038c0fe04d83421d480ea01680e239d820a09180c20e4902e17342470e6902e62a98a640a420b316802e0828452091420b1e38e760fb9242649897a416a14e18740e30d0875221780e201641fb173921640a40e32798a6a3168e7691382be07e832e14585ea213841603841fb2608916480880904dc0fe03a8b4287e917a95a40ff14d805903ac8762d0805a01bc5362a2405b03a805a0f8806e0ac805a2cb80fe0d0805a03a9d8262a98a60c1932103fc05a348a07901bc00e01680ea21c8136072806e7e280fe03a805a0729f9278199da21c818a31b8b3e7e781fa05e808a44f9c7d07ec05a03a982600784ea7e841cb21c8b2e3498a8904dc05a03a88720238b4605e82ea04d8d2631b917e56b413701680ea0ba8872023817a2d1800e01b982656b80ff34b8605016c0ea00382ea082805a526939a03f405b04d80ea00f82ea082805a0fe81ca092807e7e280667e48b06676808e1178d0e1b084fa20d88e60bc9f9a14888120d086d62d7908637f8bad03fc1367b1872604c99da029800e526838a07280ea00f82ea082805a0fe830e15281fa03a813667680a67b181ca7e2806200f82ea082805a0fe824a7e480fe04082820ab81ea1599f6107ed9da7e280621c39f923d68f5e3c9907a07e8745072c136676803e117800e03a80fa21b8c865268726324917a43f830e02987a21f6a2a615c825904dc0ea00f82ea082805a0fe845e003806e03e886e32187260728135082c03e117800e4bc80ea2459826386972e0f581ca01b87965b6841e2ce830e13c939e2f38d3a082405b14391b214380ea00f808e117830e0c1906e118805a0b2886e0da42cb7e49e8a019864e7399f89016c06619384627a280aa152805a00f845e4bc80ea660841e2ce839e0b28c1e1744463019864e152805a00f845e00392f203a84620729e7e1c980fa3439f0601b88361078b3a0e782ca30795267c59306a2185723fc980e7b9450f03a81e200f44935d6a885117c0ea0199f8e11898aa62992ba0789f090e7c066193854a0a5855d0abc39e7db42530ba95cd073ce7657340ef9fba7d503ac00e03b850e003862a094845e03a886a03b88360ab9042073834e4828a22196963239d91860ce837e0c0828a8ab8a1a1219f8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea87b61868dba079896901ac40612f8052072806601a9cee287a88501ac40612f805207280662c7805e01a91ae49184065ed939901ac05e702815e6f94053760830e489a05678a9ea281d96367034013011806a04080120148b2e2a2887281d40530068012818806a040805201182b213f887201f8a8a0328b3e1ad80aa826401301a81020148046006805a0469a026718b2a302812e0ac9a0a21c8b5e0088ace2a28b3e685816e0ff83ca13184ca67d99fe657856204c99ee168801105bc11a01a8046006805204b82b204088722a28b3e6858ace68080762ca99b610f816e060d246657416f01180220069a02947808a65a870a4ca99ed04bc01a68080762ca805a10a840667d99b649183a66578fda1348f3288d99fd046c06a046801a0ac8b2e04080460308a89046c06a0408052011801a01688720728a8a2cf811a816812e726830e75f412f81982024888fda3cca1b67a783fe166411b011805201a805a21c81ca0408a8a2cf805e046820204b80aa82191f63f68f3286d9eb20ffa89a828412f011810221c8a8a5358b3e00381ca00687a203d87ba5fc82e20b49405046c046072801a046807e1ee9ca20c38711046c01a011810203288720729c4272b8e762a783ce44c897a27d861e38e837d032c87200896be2b581ca0c3808a013a51e05098322799bb2201898213a40ab75a922101ac052011801a016806639a8d0a11b805e7c1806a02a9f0e1ab88de259860902ace4a0198b1e342840649192a901ac05e0198b1e13284924aa405378d805201a805a011999e3c784064aa80aaa148ffe3d9842a4ea80ca1e89e3e7eb805a2a780c230c40cb82d9326713406b0069e2601480662c69dea667805a28487ba3369c9277588de44790061329ada39240530069e266678046056805a1468c3604084b240790168a7905e01482b278b88721ee8b5e2a2807e2cf875678e9cca0c39c4e4b389263838d561b29e3e2a78641014c1ca78a40470468046014806a04b80ca6f5412f05b812e014811a011801a01a868a016800e07e81c212d84ba1308b2a6f99c027019c1a5d6a23505bc12e014811a011801a016800e07e81c205a842a0ff9be62519c1104bc11a011805201a80ca36740530468046006806a1a2805a12f84ca1c786ce003812e11a80527c1815fa218b2a5d6412f0579dea1189dd5046c05a0469a5a132804601a9aa26b380aa0469a5a0069b4e2ca868a1c79b5e2d9a019046c01a6d3806a6a88b2a046812e011868a016816e01f87ba6d58b2e1019ace4919b5e130817f030a54505bc05a011801a6d3806a6a88b2a046868a1e8816e1019acea71874220da2924919b5d05bc0460069b4e01a9aa22ca868a0e9811a0168046006806a1a2812e6d39aa20039b5605b9b622cf820a05f8fda3f98f32421a1b62049ace20d84b61338c6e305828105bcb2a0e98fda3cca1b66b383fe1cb9b39046c06a282806a011805a046922a00381c212f89b9046c246006806a019818204b804601682d60d0836a1e89aa248a806610184c212f9ace04689ba02a816e1f0a8850dac12e0b5801a2da42d701a839e48a424701a922a01682d60da801a01a8046019922a04b824601642d701a80460068066060922a0b58059091c34212d82450b5c4b60e2412f01a805a040901204b41836d3849e789412f01a8102016801a28982b1040c01a04b805901ac01a016806a040812f34d8d2a0ac4103016851a0e8806a30d818212c901e41c804604b9ace02a83860069b4e018870e2d184161039b566ce95da86d87ba2d88b0e20d8ff23ff900231b907a3d990e62ff8746040a0b62ee908e2958d7e24c418304b804601682d6105801a016800e05a815e0609e9e6f99ea613684be2049eae79f907630290061134183003815e11781827049f0e136a082118cc0a02ca885117c00e05a815e86d89463fc81fa70285b27c184da8188c0a11343fb75f9d862519ced0b5c046032c1c2003406b011812e00680ca016806601a82b203f82d60d0824709184c212f838a6d79a5a6d59ace33680a605b438b12f800e06081c27399be50b5c01a032806a04b8046016800e12f82d606081c205a9c0a2519be5091db4e07ec00e07084be702418300381c212f9c11032c416016406b01684160068066060812e03280467398069060db4e11e9f0504bc3ee016406b7c3847a6d5404764f8046671812e579805a10583ee1039a0a66d99f62d8806a65784da1349a1267f8c0a16a8faa02ccff216c844d01ac05a01195e61059a0a0fb99b62d8801a680840e67d993e003816a671812e0e2870e01aa1ca02c8ff287b907a3cb818267ba20207a9a161619969060c01a680856e15c996a5949a15011c046686964a59181cd011d93e006805a019858a12d99b60609a0a13080461a99a123fc8c0244286c5060c05a1278416667404712fa846657401b016801a003818201181fa4f184be4a185b609141fb011818207e9b526d98a9e6a3439f016836b00382d7) (ReplayFast.packedGroup 6 0xc182d201f811a4f0940e07f84d2135868652c803507fd56e2ea941105fc5369eda6823a48e8a3998e6209292b20e4841610483ee103808e15c85862d387820c591ca08b829e05f897a25f97d60f681fe13589024a782c60df429f21b9119092ce920a7824a21b809236ca24d0a7c4124ac424b3a28e929a092b20e484160fb840e15c85862d387820c591ca2a5817f00490ca01f804a092847605fa101092dc7a6758e127ba417f69187ba83a40cb105824a104801205f815a01f84a203242977cfa0f211da06d0a3cb1631542831058f1d092ce1683c424700482460568472608424781b9b8a11c9f3d08dc1da088cdb2882420f0e4839a030420b25b89824ba41d305d81720e4841605f83e22d48862074878a4728f9d074c17e2d4832a10488920fb8392649880a25f89e6076858615c850241684da13483763a0861e0e5413705f832a2d4809e0fb84161048392649880a2798682161821e0768c5a04d84da13483760b0861e4b8413704d81d2130820907ecade07e420b0e688922028b92472a1ad07ec91648141f7004995212599b107bc4162f28801079cc6e7be98d1060c39245e8b52092a24505bc16e06080ae7e241af30e80ae6379b55068c5123c391a5060c16e02b84a27ee417f1049009057cd46057416f6c59b821239b4d057c8fe12f84c2a60415b6df994a6e2880208d413331fa83904bc59a108841642f412b41694b2391411b19a918a05841031ee82da116848e7cd40ff608847603240df200807e42980ca126828d032ca0283740b35ac849624440771898ba101ac7ba198405b47b9111014d96670987ba70c404b14c99bd011dfb21ee9fc1006c39238b8bd615b8d75004c01203f83ae0d08012011805a10580de012940e0fb805202c800e0e8815a146801a11284a6407a29e3e5a1160778076574401b00480ca037804a50380b2016801a10582b2103806a4f08a9e1b840cb0048586032406b004804601a805a023801a10582b205c82ea10382860e482720bb810213481ba06b81ee310890214086d615c919d040c04600482ea006805a10582b201a828602383ee01482eea4f81720e4921a8f782ae2a7861e47297d6507404b037805a006801210582b202c80520fb840e08a82d233da56e24081a201284d2a3f81f664040df02c80520168012011801a10582b20fb820e03740cb011801215b81020c380c9040c0b20198052016801200684160fb840e6809a1267d99b66829a1667b870e2c68e423008cda0e18e0e5d840cb004806a20d805a00684160fb83f901ac01201a858615b80c901ac046016801a00484160ac8052023a51e05e814260c82d20e496be40b80b201983ee10383162a79a1a01a87a60a580de50340cb016801201180b2023a2c2103932616440b3011805a006801210582b22d1810221c8a89014c01a016804600484160ac8d1e0148b4621ca545014c05a006801210584da13083ee0198fb201499c666d9a0a301813202ca845014c05a004804600684160ac84c204699560ba82ca398805a011801200684160ac84c20fb84da019995603282ea04682ca291840e01a84d66408392625805216185721e985e60a7829605894264f6411b0508355014c01a0118012016841613083ee0199956103806a046801a0168046004841610383ee01984c21368fb265580a6135990201485420c38591014c01a0168046004841610383ee019806a01490764228f323daa1b60d89e9282d856e715406b01aa009014c052046e05a1c8a085014c0660149e9e8199fe686d85aa383856e3fe87a64148409032c3ae004406b8009ce67a5405373987467a4856e41840130168012133805a01180121308052344806a032842a2cc981665540cb016804600484c2344806a3c79956030806a3d180260c180ab2db91ca3a38e8a38b93f22a7861d01acb2e05f4053016804600484c231c801a14682b234784da003843e13585fe0148c3621c91ea303817e2b58b3e0178cd222a806a8568a7a0b48c9601f865202a80f667f862205840ab50389d61a7406b0ac834244c861d017ccce25788fd014c01a0168012130806639a8a124aa9ce6789846e7c14013016801201784be014405f01684b600440530118052004843e017a1f6016804600682b201a84ba04f839a0d0807642880aa3a08e8e25e94b216090d2216817604a91d102ac61e38d8e8d01dc06a016801a0ac84ba64080660d0800e0e68a9e0b48c962a4807650380f601f88e620188222668a463b4867d01dc01a31283f901ac01a04082222e9405f66d995e667801a68080762ca92466844053004801a01684060149a026679a1266d80762ca84be0604053016840610a8012011801a12e84be01481ca01a9e368189c1a842a0127aba04e01780a616a975a0ed406b10a840612f8052072806612e844a056851a300806a78997765df84a66f59e167759e221c380622c6901a0298b66a2185aa7328ff23fe8ffe0f0830e3e890523d99c4e0a5a0b6)) (q (ReplayFast.packedGroup 6 0x2d1a7ee0d18416103961e20d97d6362806e21a90ca01f8902178811a03c984a014804a3c49a2501bc376042403b021803a0a1825100ec0360218c1a55584be01b839a12e82a60df803a0ad810604490c100ec06e00d8086306955612f84ba0a9837e12d84c214d839a02c8e8600e80a6281815e0ae830231a843e47c81fa4808ce100ee30e14d84be0e689722648a2e29b867200ea876391831e47091ba6bd83c502cc08612f800e00d8e7e07d80b25ba81c25b240b3021806e00d809b30695560df822a281408701b80363a28e8e02c967e41f8a0a586815e13084b612e84be22182a6021831a0c7837e0ae809a0ad87de10f4087221839a0bd845203780861f892a624040df037861e3b4899a52c882a0a4804d037ce2e03a40b33a3839a00d841210385a615c858612f82f60bc868295b84ba4628702010406f12e8a6a00d806e00480b203780a60a181ce03288823a391e20608221037c0362a7831a0c891de8e7858624b40b30e6823a00d85e229a8e8a3a18c1a28195560c08586292898615d858212d811a17e84965a9406f29a839a00d842e104840210980a601b8e8a3a18c1a34d91de2818b3ea7a830246184c20f940a700d8a0a3068a06555830229280b2629406f00d839a08e85e22a7831a0c891de8e785760468f5100dc0360e6813e13090a201b81760298c8621688725a28d4612d84ba12f82a603f961a03e804e260906a03787022a7803103fcc8629a8a722638a6e19c890219d90b602285ad03ec03601b80a604f88725a284be21690a212e84b63518456321817620d84c20e687d60cba9da0e08ada03780b60b492a2239803285194b21f286be315915a65f9cf27399d99037d3ca043a91252ca7323b48675029c03604f968a00da1f600d806e04f845602981d208880fd029c0a600d806e14d867204f845612e81760e684be14190a203780fa03f8862049a3b63ef9765049c13e0e690a2586804e0c187d62fa85c696540ff874887903ec37e42640df14d84ba0b484c20e6867218784be3b4898626687024e68225029c03604f8da2115408b0df803101bc03604f90a201b8e8e5a2a9a6004817a3bd809202280de34f8e2e19c909a0e0939a0829471022c03604f817a0228ef6428806e5a2a9a635184b612e84be0e0a1d205782a602d92a22a780a618886be4b140a70b48a7a003843e51c88da02993d61a7940e50083324ef40a7004a9b202992c61aa8fc9029c6de312862d01be1f600d403b29d8a6a29c803a0df403700d80a601b80c21058412074807e03e829603fa4aa88240fb029806e00d80c2074807e00384120e899aa03d83ee1058a6a21d886605f8e760b280f901bc0a60b48a6a00d81260629efa01b819e01ea48605e89e61549aaa39d8aa1067c18a7be80360678e2a8dd81e5067c0120b78802072406f2d1806d049c03606740a700d8126029819f3c782820a5841207b807e32480fd029c126029830e0c180360629efa0678e5639f8e7634c9292595823601e842605e866e050833692b42377be82de00481e6072c00601f87ba6088466794419f0629efa0e8841207b8b4666a807e3248a8a34c817f83d87ba8384127029830e0c1800e00d883603082ea0e88286105841207499aa01f80f60498c6a21d886631980da4c8a0fe838952672d412701f812603040a7003803602980c20e8841610483ee07499aa01f80f603e41270a580fe0ca823503fc0fe00440fb20da88e76e9cf621d836e76b40a700d80265af80a605e902e050a88e7708e763b340a700d914e460403700d8d3621c8a8a2d180a6022830a0c3817a05080fa23f931a333926e39d861e13a8eae2618da503ec0a600d8d3621c8a8a022830e2d180fa23e9bb20d484e903ec03634d80a6022830e04988722a28b3e25781ca08a817a9478b422d188da85a807e92180f9049c97626084ea88140fb00484d683584ce10f862205891121199e4679087ba66840a700d8d3621c8a8a2cf8b460088ace0ec403700d886e1ce803621b809205e814204996be3f58012009902e03e998205f85363d18a123928e6a029a12e7308a9e1e887ce4c3931a2238a6e4248cce1339d22472861e10f8e722c08dfe00e824a0c9819e3df91263ca916e2eea8422ae8d8679c849a776403705f80360a38a9e84b428f00d80c25af80260088f4605f853630c930e29b87860a3861e1be90ba44c807a109883240ba4ae4458e722d5877d0a3c0c24c3878629b96be00980223d18e5e43589b692b85be022824a42d842a010424b1bd837e49a40370a1841610483ee023803629c8e5e92b906e20d83060a3403700d8e8e399853605fa39e103841210583920eb91ca092861e46792b617d424b023841210583922a78a920c590ca087856e01f824a0fca0d669b8d8a23e424b1048012103841604681fe444956e11d93ed07fc40e10584d61808df677ea50100dc08e10383ee10484160a1839205f853639c85862d385720ba8da292b906e18788e640b82ee) (ReplayFast.packedGroup 6 0xb688e61878dfe467927615e854903fce5e023805a0e480422d4829e47284f60af861d039ce8e39780421e880e608ba209039ce8e3988e5e39980b200d8012153805a0e480429cd82da1ee94ea2f5861e2a790c502cc13e428808e0168392010803687d8e8e36585862d3857236880b20c580e6187a5c6262800a37080ba140837e03ec1b224040e704f90a287d8e8e161803602c83160ba805a2a780e502eca3202e40e7874965e02ec3d621e40b30c18215016c05a5a4805a003803637c814a5a2405b00d805a2e3403b02c8039011c392011405b01080360eb912e2a2887202e40474808801010c03601080460168e8a399838244b405b01180e6023805a05e814201080363bd972e4bc96be40b8d0e0ba8a4a39883ae6bf91c9016c0e603c80460238f0600d80424bc81729a3805a115838287480fa1618d9615c857e2b689e2465898a338a9ae140405b039804600d80424bc8012153805a3a38b4e365857e1fd8bde09840fb0ba81e103cc32a01740e700d804200f405b00d92f23988e6601694ea28f813a278810201f40df33e9835032cd82610404701080361e792f20118e8a3a48e622d38595011c04200d801206880460ca816e299888a01f87ba06b4047010803600481a21e7805e05b8c824788f061ca805634e81ae1ee807e9cc8046032837e46884de11040cb08a8cf5011cc821388441010c03631980460ba9c363488d2e032a6ea01080e29b68a05032c036a638e2a00140470118c6600d80ca34b80de017804300480421228159037c0ca34b8e760ba8046319801200d808e3bd9746017834a1168041032c0460e48c5e319801200d80ca4a680de5af80220238ef6343805e013814203980ea01f878aa63860e438a75503ac7a2081818d039cc523179df60b340df0118392032929a00380362e38df20f4814a4288fcd011c39201140cb2b78d9605940bb0638011011cc523488bce0694043200807e01199e1001c012010880201f801200180ba708804502ec74e00440071ee800502dcb4221a8c6d02cc01201f8c929fb85d5029dfd6184a089021cb46306a7ee0548d02084406f19d861e2f491c9017d17a43f8431016cb3a09f40532468e7e07c9321012d6fe65c9aaa39d9551010de5a11f9fc100ecb469fb8c6e51c866100dc03600e804295a804a03082e6241805223f9d1e48a8ad61e1a7a639f8e762b391ea01686ee017a8f246e8232430405b00e804203080360b9922a2b5831295a804a241a7a639f941a2fd863e10d405300d803a010a56a01280c20b988fe48aa7a62b386ea26d8556187404b00e8036010a56a096803600e94c2010c0421048036014831e0bd8a420c8aa1e00e841601682d20218e7e2a78a9a8a9804a027806d021c4161048036014831e0bd8a42a87803a3a180a602183920ea8f9d029c05a105841200d8052a8780a6279a15619e8805029c036014aa1e3a18416104803a021c07e088801206681961ee9799016c39200d80520c782ee0c8837e14d803a0108412105a2ae103a56e016804a33d890274783aa40b405b45ea20a21aa1e1010c036014831e0bc82f60c8aa1e14d839200e82a23a28e8e1048a9e15c8682105840e0fba2ae09b805a88291da010405b33d8b69014c53600e80361618052a45805a0a88e921048a9e07685ba103a43a2da405b00d8052a458a4628f80960e4803a1048b460fb91ca08a821e016871a0df815609ca5c2013405b0148e6614da7ea20d8e7658783922d191ca0fb840e1058412004856e397803a00d85e2585811a07f807e88281c64444053025858614d82860e4803a00d8e8e3a182ea08a856e087823e15e84122d192ee00483ee0148a4a0cb82f60bb830201b808602980b201f80b63b7811a02e80ca1348059032c2f646694b246a868502ec00e13584da09a997d02dc9024a981aa333812a18740b314d87321c5919e9cc8d7646a861e1d680ba85340a795192a623f88fa2a4a9c1021c86a9b0406f104839200e8036012a6c28828f9e04d40530ba8a4230589229fa8856012c802091807d00ee1d200d803a012805239d903e00e805239e8e76012803639984b613084be003806e10b9efa21a8086654868a6af9a6a6ea9b866b59d426e94087004849624281f501bc05200e80360e68e62a8790a212f84c212d804a39d8e7a01b80b60b485e20038c3608084ba397844a1468086167862210f86da04580e63f180a605a95a5029c1de6de8f8a3e394124058fb612b84aa0a69ad60ee86aa185408700d9d9605884260219aa66b49b766db9a5e6508b1237b4087004849666881c26f6406f14d98323f1886a36289022f6878a5f5880694084267654053012803a12e85363998036a458e62397839a3d480522a08e721878bd6155837e18f8161014c0360bf8a09012c03a428802e14d84c212f8036a87a9160e685860128052220825603240533a480362a781da4f4404b00e8e6200daa1e15b84ba14d84b613084be4288e5e291839a39d8412))) (q (q (ReplayFast.packedGroup 6 0x180120838c66030887221d8866006807a0ba841a1088c6a05c80261e8810e090811e013902e754805209d80da4a3803a1478526121843a1a89c9500edfbe7e09fe272390b249d40270018012030887221d803600683f60ba842220d80267e39fb27b49e8e7f08b6200e9bfa8728ff241e804239d8e7e6159fca5948cfd010c036063403b004803600180c221c80267e382ea1068c6a319820e20c8052063402700d800e00180120838c66030887221d886600683f60ba841a1088c6a1498026001807a20ca4f21769619009c69614980261169f326fb9e827cf8b0e2ec9d1638383060369f45009dd8281ba0567039ea20c18b0e2ec80da4c892d1006c34a60e845a6294013001807a05e8036012800601e817a07580120b4a37655a401300183f60ba81d62d196be004841a108830e01e817a050802640b818a947802200d801a92b8986245800a4ff8afe01f8d0203a98c5006ce6239e91ca164856200a82cd004c036258400700d8042004801a00e804601680622a28b2e2d080062a78962006a1f60164063016801a004a1f6030405b004803600f4047004803670d403b006801200d803a5a4955100ec01200d803a3998e76156403b0068012010803600fa1f600e80c22cb8a8900ec01a004804200da1f65bf80c265ca4ae024931244c97f223f90d218789f626d86fd006c036004879e005e6eaa3984825738e7670d4013023803a005881e004888222188ce038a209004c03a005881e29b8046023805a0108b463168e7e0048a06073857a0f587ae21f88d2187401300e80162078a6e0168e76586808e0e4800e00d8012211887e02781a9004c0160168e7600e8036023934a1d782ee00496d639f8c5a30d8046010800e23488ce02d861e039807e111927a2f9a78a1ee87b6149830214f8a1a5704017011803a20d808e0168042004800e00d801600695122a7834e187890237f87a2002806a3168e7602d88560948a225b5963249e8a4a0188b220c087422868f3d01ac9f20e48e8e3998e62941872a4808b521df401b023805a00d801a39d8e72320814a115401b005804600e808e016804201a8c5a39f80b6006831a0c78a9e15e861e90e890101ac0360d38e8d006c2f60bb8fd228b8a3a005804600e808e016804200480362d18c5a02d81ce5b5927a00689021be80e61a6a8e9006c0363bf88e62a4a32a01a807d005c04600e808e0168392010800e00d884601b801a28e8a2e290a59e0bc82ee0bd94fa073887e3168fd203480e2196a20a00580e62a6825e2dd8dea1a181b5006c05a023803a01b800e00d88460118392010831a0c785a616180962d185ce1c182ea087857a925801a013861e03580ce0348a9a177a32a110406f39d9171006c39200e87be01680363a385162d1857a75492b60068ea9011c392397808e00d803a0168ede0d38e8e2d18c5a45a8ed629c800e01ba7420d682ee1a085ce15b823e89b98524d285164619d5221180467ed406f397808e00d803a0168ede0d38e8e29c809a02380360168ede039904a023803a00d805a3b780e69e280420d3a30e0a280123978e8e3168836003801602d927a58c830228695261219879005ca420e4803621f865a027a20a0c08016064403b023805a010800e00d806e2d1a7ee31ba546288934a3058d5a02a8ed63b7803a03d884696c8146258833a0df81be27d805e3ee40f701b808e00d80429fb8a224d28b4631b8d5a01680aa3b7a546305983205188fe0e482f20ea92a5039c37e19640ab01b808e00d80429fb805a02a80b2010805e02a805a18789061be913102cca9e19640ab023800e00d806e010a7ee288934a2d18c6e35689620168e7e01783027188a1a121959a05a9b1901bc08e00d80560238036016806e2a7836501bc0aa0238036320806e05290a23a3805a0108da218740ab0238036320806e05290a23a384f201092a200081ba693a1d2268899a22e89060d985860df857e85d406f023805a010800e00d88465448a9e01b8b3a2d4873d01bc08e00d8042016800e21195122a7800202a8a4260c8cce01b40ab023800e00d8846010805a5448a9e0008a6e1da8c8201b8e5e8748a4901bc08e0038036211804201695122a789060e4861e01b805e44c408f00d80b23bd896200d801202c8ef6343804207581025cb808e05e81420e496be40b805e0168a9e60c93f218791322ce80a902cc0e6219887621c805a39f8e760ba80b220d839201080120038036042826604498560cf8cfe045807e03d940e1499fca5499fb1045c2ea039805a39d80b221c8036219810a04498560e4826639f8042a63841e045837274f41170048f7604b41130048036212410b004884a1f540e70ba80b2023805a00480365cb80e639c82fa41b810304c848ea0e40ff0e48f3a15f821a37d8379039c0b200d8012010800e1b98e8e39780e6116848ea0e91b208b886e0c384867cd892615240e73a38e623978e6600d80b21b9805a0e48042039807e4809d6603fa736) (ReplayFast.packedGroup 5 0x1841a00480360ba800a4bc80163bf801a0bb972e1ef842215a817209c83f63be8a3e39c8be226f877e3778976277a4f29cd9092240401b022801d002c036004803e0068012001a9a604f8456005803615a92f21618b4e15c8d96008800a4e6826600c400b2628a3a02e800a14083160418a9e0df80fa18740230018036004a9a604f845615a83f615c857e2d3858610890a220d80164bc800e3358f0604e802602880be04180324e6898603780ba0328b0e34593fe2ff80222d88b5e5f14023008870e00a98665c397c25b8991e0ef838e07a80723a68ff20618f2d00ac48e31397ae7168aa9008c0665ec895a62f401b0ba80160068eda3c1801200d802e39c803a008802a0058e7200480364d780f2001856a4bc953e0fd81220eba5324728d0e9cf402b09e8076007402300e8036004802e006935e15b802200480364d780163b6827a39c8e664bc83ae18c91ca34382cd008c01600b8e7200d8006004935e108803a398856e291801a03c856a4bca8ba048a532008802a158403b005802e006801200d935e03c80065af80c602f8fee9cd402f005801a3b68f0600480364d78006108972e15a92f23a3a4ae6aa858615c8db23658026043810627f914600782ee41b87be09380fe2e6401f0df91b1006c01200d935e5cb8016001856a4bc86720068e5e3b78e8e6aa858615c801e009c50216391d1007d35e0fd80be1bc401b005861e004803600691b22a78131006c00e147852614e401700d8546004c006003803600485c2005801a306845200b814a007835e0faa7d60298b46106825200e82ea39e91ca1928b5a2c28a0615b822a90c87a22ee91224438d863589b361229f69007c01e0068c1a114814e874801600d8012170800639d804209482ea00989863638c660f683dd010c48218e402705383f60ba8085007c01a3068452004800600d8a6a0078e76573848200282d255a401f001801a3068452009801e00b80360048aa20b481228dd88e603b403b006801600480365b18b8a39e8251009c9e627b9569006c036004801a00480369ba800610680824d28a22170802600e804239f8d2e01181f2013810601282ee039404b00d80b1011cd5a461a7e9010c01200d8b8d00ec01200d8039009c01200d802600ece762e3402700480364d28a22145802600480369ba8b4600183f64d28a22438a7ea35681461424027004803634b8b8d006c6d21a3848a1169aed005c00600480361088015004e1f600d800e)) (q (ReplayFast.packedGroup 3 0x6b800e000805e33595be3ba8bb6448910e008851e02b82aa3838635008c0223838d863589b067d984a27d840230aa9f9e1289fd9005c006006801200d800a320801e3a390a255a80161e791e21088a9e1399172017401f006801200d800a1e7801647885861a08a9e015401b002801200d879e478800615a92f20ad8106430400b005800600d801215a92f20ba800a006996e769935e38c8e2604f87fe597401b0ba800a004943a00d92f200184223688e8e13b801a18f85ca09e401b00d80120ba800a3688e8e13b80064bc801a92189f288f941d006c2ea00280123688e8e) (ReplayFast.packedGroup 2 0x48036002879e00183ae0004007001801a00480360028c820078e8e428956a87488821f8a505000c03600492f20028c820078e8e42880061e7801a55a91ca1e28016052a1d24248b5a10696ce1e8aa1e15b8422)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1661:=zu 31 1 [30,15,63] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1670:=zu 31 1 [27,15,63] (by decide)
  have Z1671:=zu 31 1 [23,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2738:=zu 53 0 [52,55,21] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  intro h16 h22 h29 h40 h64 h72 h78 h84 h87 h90 h93 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u94 := (R u126 (R u90 (R u78 (zu 29 1 [25,13,61] (by decide)) 78) 90) 126)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34937 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 5 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨(R u84 Z1021 84),(R (R (zp true [11,28,38] [] 0 0 (by decide)) u29 29) u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1886,(zp false [20,51] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z165 u20 20),(m.conC 10 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),(R Z165 u20 20)⟩,⟨(R u87 Z1195 87),(R (R (zp true [26,28,47] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2100 u72 72),(R (zp false [39,54] [40] 1 0 (by decide)) u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2868,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2868,Z2868⟩⟩,⟨⟨Z459,(zp true [11,55] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1419,(zp true [31,41,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3054,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u78 Z698 78),(zp true [47,55] [16] 1 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1676,(zp false [9,33] [40] 1 0 (by decide)),Z1676,Z1676⟩,⟨Z2522,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z2522,Z2522⟩,⟨(R u126 Z3303 126),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 26 2 (by decide)),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u40 40) u94 94),bk65.1.1.2.2.1.1⟩,⟨(R u84 Z1040 84),(zp true [11,37,38] [] 0 0 (by decide)),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1965 u40 40),(zp false [23,51] [40] 1 0 (by decide)),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2746,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2746,Z2746⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 54 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1254,(zp true [26,41,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2204 u110 110),(zp false [3,5,30] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2885,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u90 Z505 90),(zp true [26,47] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R u84 Z1450 84) 90),(zp false [3,27] [40] 1 0 (by decide)),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [3,39,63] [] 0 0 (by decide)) u40 40) u64 64),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3101,(zp false [17,30,33] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨Z756,(R (zp true [7,14,37] [] 0 0 (by decide)) u72 72),Z756,Z756⟩,⟨Z1754,(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u40 40),Z1754,Z1754⟩,⟨bk113.1.2.2.2.1,(zp false [5,27,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3325,(R (zp false [20,39,53] [] 0 0 (by decide)) u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 3 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨(R u22 Z1107 22),(zp true [14,26,59] [] 0 0 (by decide)),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R Z1993 u110 110),(R (zp false [27,39] [40] 1 0 (by decide)) u40 40),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2801,(R (zp false [9,23,39] [] 0 0 (by decide)) u40 40),Z2801,Z2801⟩⟩,⟨⟨Z302,(zb 59 1 (by decide)),Z302,Z302⟩,⟨(R u90 Z1349 90),(R (R (zp true [28,35,38] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2960,(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u40 40) u94 94),Z2960,Z2960⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [28,47] [16] 0 0 (by decide)) u29 29) u93 93),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1604,(zp false [5,18] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨(R (R Z2457 u16 16) u40 40),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (zp false [18,20,39] [] 0 0 (by decide)) u40 40),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [7,28,47] [] 0 0 (by decide)) u29 29) u72 72) u93 93),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1807,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1807,Z1807⟩,⟨bk113.2.1.1.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3388,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 38 2 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R u87 Z1178 87),(zp true [14,31,59] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2046,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2046,Z2046⟩,⟨Z2830,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩,⟨⟨Z354,(R (R (R (zp true [7,28] [16] 0 0 (by decide)) u29 29) u72 72) u93 93),Z354,Z354⟩,⟨Z1384,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u29 29) u93 93),Z1384,Z1384⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk43.2.2.2.1.2.2,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u40 40) u64 64),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨Z609,(zp true [31,37] [32] 0 1 (by decide)),Z609,Z609⟩,⟨(R (R Z1649 u16 16) u64 64),(zp false [5,57] [40] 1 0 (by decide)),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(zp false [5,18,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3258,(zp false [20,23,27] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R Z960 u20 20),(zp true [11,14,31] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1859 u40 40),(zp false [18,53] [40] 1 0 (by decide)),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z2654 u20 20),(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u40 40),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3439,(R (zp false [23,39,51] [] 0 0 (by decide)) u40 40),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 20 3 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.1⟩,⟨(R u84 Z1027 84),(R (R (zp true [11,28,59] [] 0 0 (by decide)) u29 29) u93 93),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1890,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z1890,Z1890⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u84 Z181 84),(zb 48 2 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1199 87),(zp true [26,31,37] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [51,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2873,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2873,Z2873⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [14,35] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1434 u20 20) u26 26),(zp true [35,41,59] [] 0 0 (by decide)),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R Z3073 u64 64),(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(zp true [55,62] [32] 0 1 (by decide)),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.1.2.1,(zp false [5,23,30] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3307,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z35,(zb 27 3 (by decide)),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z35⟩,⟨(R (R Z1093 u86 86) u93 93),(zp true [11,38,59] [] 0 0 (by decide)),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1970,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z1970,Z1970⟩,⟨(R u126 Z2762 126),(zp false [9,17,54] [] 0 0 (by decide)),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 55 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R (R Z1279 u26 26) u29 29),(zp true [26,47,62] [] 0 0 (by decide)),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2891,(R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64),Z2891,Z2891⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [28,35] [16] 1 0 (by decide)) u29 29) u93 93),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (zp false [3,39] [40] 0 0 (by decide)) u40 40),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨bk45.2.2.1.1.1,(zp false [5,6,17] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3105,(R (zp false [17,33,39] [] 0 0 (by decide)) u40 40),Z3105,Z3105⟩⟩,⟨⟨Z775,(R (R (R (zp true [7,26,28] [] 0 0 (by decide)) u29 29) u72 72) u93 93),Z775,Z775⟩,⟨Z1770,(R (zp false [15,53] [46] 0 0 (by decide)) u16 16),Z1770,Z1770⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u40 40) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3333,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 34 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.1⟩,⟨(R u22 Z1111 22),(R (R (zp true [14,28,37] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2012,(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),Z2012,Z2012⟩,⟨(R Z2813 u23 23),(R (zp false [9,27,39] [] 0 0 (by decide)) u40 40),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z315,(zb 59 4 (by decide)),Z315,Z315⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (zp true [28,35,59] [] 0 0 (by decide)) u29 29) u93 93),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 Z2973 126),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z573,(R (R (zp true [28,55] [16] 0 0 (by decide)) u29 29) u93 93),Z573,Z573⟩,⟨(R u87 Z1615 87),(zp false [5,23] [46] 0 1 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2478,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z2478,Z2478⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,31,37] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [17,39] [46] 0 1 (by decide)) u40 40),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2626,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u40 40) u64 64),Z2626,Z2626⟩,⟨Z3395,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 1 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.1.2⟩,⟨(R u87 Z1182 87),(zp true [14,37,59] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2077,(zp false [30,51] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨Z2834,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u40 40),Z2834,Z2834⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (zp true [7,31] [32] 0 1 (by decide)) u72 72),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1397,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u29 29) u93 93),Z1397,Z1397⟩,⟨bk43.2.2.1.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z614,(zp true [31,41] [32] 0 1 (by decide)),Z614,Z614⟩,⟨Z1658,(zp false [6,17] [40] 1 0 (by decide)),Z1658,Z1658⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,18,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3263,(R (zp false [20,23,39] [] 0 0 (by decide)) u40 40),Z3263,Z3263⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(zp true [11,14,47] [] 0 0 (by decide)),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1869,(zp false [20,23] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨Z2662,(zp false [6,17,20] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3465,(zp false [23,51,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 23 0 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u40 40),bk65.1.1.1.2.2.1⟩,⟨(R u84 Z1031 84),(zp true [11,31,55] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨bk109.1.1.2.2.1,(zp false [23,27] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [6,33,39] [] 0 0 (by decide)) u40 40),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z189 u72 72),(zb 51 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u22 Z1216 22),(zp true [26,35,59] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2173,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z2173,Z2173⟩,⟨Z2877,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [26,28] [16] 0 0 (by decide)) u29 29) u93 93),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 (R u84 Z1441 84) 90),(zp true [38,47,59] [] 0 0 (by decide)),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,30,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3078 u64 64),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1731,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3315,(zp false [20,30,33] [] 0 0 (by decide)),Z3315,Z3315⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 31 2 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.1⟩,⟨(R u22 Z1099 22),(zp true [11,47,59] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1976,(zp false [24,51] [40] 1 0 (by decide)),Z1976,Z1976⟩,⟨Z2772,(R (zp false [9,18,63] [] 0 0 (by decide)) u64 64),Z2772,Z2772⟩⟩,⟨⟨Z251,(zb 55 5 (by decide)),Z251,Z251⟩,⟨(R Z1306 u93 93),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,6,39] [] 0 0 (by decide)) u40 40),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [28,37] [32] 0 0 (by decide)) u29 29) u93 93),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1458,(zp false [3,51] [40] 1 0 (by decide)),Z1458,Z1458⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,6,39] [] 0 0 (by decide)) u40 40),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (R (zp false [17,39,63] [] 0 0 (by decide)) u40 40) u64 64),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [7,26,47] [] 0 0 (by decide)) u72 72),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1775,(zp false [17,20] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3353,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,(zb 35 3 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z88⟩,⟨(R u22 Z1115 22),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z2021 u40 40),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2819,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u87 Z340 87),(m.conC 7 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1361,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u29 29) u93 93),Z1361,Z1361⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [28,59] [16] 0 0 (by decide)) u29 29) u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1621 u93 93),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2482 u110 110),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R Z3235 u64 64),(R (R (zp false [18,29,39] [] 0 0 (by decide)) u40 40) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z883,(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),Z883,Z883⟩,⟨Z1837,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z1837,Z1837⟩,⟨Z2639,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),Z2639,Z2639⟩,⟨Z3413,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,(zb 42 2 (by decide)),(R (R (zp false [33,39,63] [] 0 0 (by decide)) u40 40) u64 64),Z139⟩,⟨(R u87 Z1186 87),(zp true [14,47,55] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2083,(R (zp false [33,39] [40] 1 0 (by decide)) u40 40),Z2083,Z2083⟩,⟨Z2847,(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),Z2847,Z2847⟩⟩,⟨⟨Z406,(R (R (zp true [11,28] [16] 0 0 (by decide)) u29 29) u93 93),Z406,Z406⟩,⟨Z1404,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u29 29) u93 93),Z1404,Z1404⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u40 40),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z618,(zp true [31,55] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1668,(zp false [6,53] [40] 1 0 (by decide)),Z1668,Z1668⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R u126 Z3294 126),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u87 Z979 87),(zp true [11,26,37] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1876,(zp false [20,27] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨(R u84 Z2669 84),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3493,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 2 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.2⟩,⟨(R u84 Z1036 84),(zp true [11,35,38] [] 0 0 (by decide)),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1939,(zp false [23,30] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨Z2731,(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),Z2731,Z2731⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u87 (R u84 Z1232 84) 87),(zp true [26,38,41] [] 0 0 (by decide)),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2178,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,⟨Z2881,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u90 Z499 90),(zp true [26,35] [16] 1 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1446,(zp true [41,55,62] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,39,51] [] 0 0 (by decide)) u40 40),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3090,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3090,Z3090⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1745,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z1745,Z1745⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,24,39] [] 0 0 (by decide)) u40 40),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3320,(R (zp false [20,33,39] [] 0 0 (by decide)) u40 40),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 11 (by decide)),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u40 40) u94 94),bk1.1.2.2.2.1.1⟩,⟨(R u22 Z1103 22),(zp true [14,26,31] [] 0 0 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1985,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z1985,Z1985⟩,⟨Z2787,(zp false [9,20,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z282 78),(zb 57 3 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1342 90),(R (R (zp true [28,31,55] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [28,38] [32] 0 1 (by decide)) u29 29) u93 93),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1579,(zp false [5,6] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,9,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u126 Z3185 126),(zp false [17,53,57] [] 0 0 (by decide)),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u78 Z816 78),(R (R (R (zp true [7,28,35] [] 0 0 (by decide)) u29 29) u72 72) u93 93),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1781,(zp false [17,27] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.2.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3373,(zp false [23,27,33] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 37 3 (by decide)),(R (zp false [30,39,51] [] 0 0 (by decide)) u40 40),bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1121 22),(zp true [14,31,38] [] 0 0 (by decide)),(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨Z2032,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2032,Z2032⟩,⟨(R u87 Z2823 87),(R (zp false [9,39,53] [] 0 0 (by decide)) u40 40),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z344,(zb 62 3 (by decide)),Z344,Z344⟩,⟨Z1368,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u29 29) u93 93),Z1368,Z1368⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z592,(R (R (zp true [28,62] [16] 0 0 (by decide)) u29 29) u93 93),Z592,Z592⟩,⟨Z1630,(R (zp false [5,39] [40] 1 0 (by decide)) u40 40),Z1630,Z1630⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3239,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3239,Z3239⟩⟩,⟨⟨Z936,(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),Z936,Z936⟩,⟨Z1851,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1851,Z1851⟩,⟨(R Z2650 u20 20),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3432,(R (zp false [23,33,39] [] 0 0 (by decide)) u40 40),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z156,(zb 47 1 (by decide)),(R (zp false [39,51,53] [] 0 0 (by decide)) u40 40),Z156⟩,⟨(R u87 Z1190 87),(R (R (zp true [26,28,35] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2092,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),Z2092,Z2092⟩,⟨(R (R Z2864 u40 40) u64 64),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,35] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1410,(zp true [31,38,55] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,24,39] [] 0 0 (by decide)) u40 40),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,20,39] [] 0 0 (by decide)) u40 40),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [35,47] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1672 u94 94),(zp false [9,20] [40] 1 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3298,(R (zp false [20,27,39] [] 0 0 (by decide)) u40 40),Z3298,Z3298⟩⟩,⟨⟨(R u84 Z1017 84),(zp true [11,26,62] [] 0 0 (by decide)),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1881,(zp false [20,30] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨(R u84 Z2673 84),(zp false [6,20,53] [] 0 0 (by decide)),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3500,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 0 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u40 40) u94 94),bk1.1.1.2.1.2.1⟩,⟨(R u84 Z1022 84),(R (R (zp true [11,28,41] [] 0 0 (by decide)) u29 29) u93 93),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1887,(zp false [20,53] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u84 Z175 84),(zb 47 5 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),(R u84 Z175 84)⟩,⟨(R u87 Z1196 87),(R (R (zp true [26,28,55] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2101 u72 72),(R (zp false [39,57] [40] 1 0 (by decide)) u40 40),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2869,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2869,Z2869⟩⟩,⟨⟨Z463,(R (R (zp true [14,28] [32] 0 1 (by decide)) u29 29) u93 93),Z463,Z463⟩,⟨Z1420,(zp true [31,55,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u40 40) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3056,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3056,Z3056⟩⟩,⟨⟨(R u78 Z699 78),(zp true [47,55] [32] 0 1 (by decide)),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1677 u94 94),(R (zp false [9,39] [40] 1 0 (by decide)) u40 40),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,23,24] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R u126 Z3304 126),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 26 4 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨(R u84 Z1041 84),(zp true [11,37,62] [] 0 0 (by decide)),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1966 u40 40),(zp false [23,53] [40] 1 0 (by decide)),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u22 Z2747 22),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R Z1275 u26 26) u29 29),(zp true [26,41,62] [] 0 0 (by decide)),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2205,(zp false [3,5,33] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z2886,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z2886,Z2886⟩⟩,⟨⟨Z512,(R (R (zp true [28,31] [16] 1 0 (by decide)) u29 29) u93 93),Z512,Z512⟩,⟨(R u90 Z1451 90),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3102,(zp false [17,30,51] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨Z772,(R (zp true [7,14,47] [] 0 0 (by decide)) u72 72),Z772,Z772⟩,⟨Z1755,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u40 40),Z1755,Z1755⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3326,(R (zp false [20,39,57] [] 0 0 (by decide)) u40 40),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 33 4 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨(R u22 Z1108 22),(zp true [14,26,62] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1994 u110 110),(zp false [27,51] [40] 1 0 (by decide)),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2804,(zp false [9,23,53] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z304,(zb 59 2 (by decide)),Z304,Z304⟩,⟨(R u90 Z1353 90),(R (R (zp true [28,35,41] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u40 40),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z559,(R (R (zp true [28,47] [16] 1 0 (by decide)) u29 29) u93 93),Z559,Z559⟩,⟨Z1605,(zp false [5,20] [40] 1 0 (by decide)),Z1605,Z1605⟩,⟨(R (R Z2458 u16 16) u64 64),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [7,28,55] [] 0 0 (by decide)) u29 29) u72 72) u93 93),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,30] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3392,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 38 3 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u87 Z1179 87),(zp true [14,31,62] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2047,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Z2047,Z2047⟩,⟨(R u87 Z2831 87),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z356,(R (R (R (zp true [7,28] [16] 1 0 (by decide)) u29 29) u72 72) u93 93),Z356,Z356⟩,⟨Z1385,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u29 29) u93 93),Z1385,Z1385⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z610,(zp true [31,38] [16] 1 0 (by decide)),Z610,Z610⟩,⟨(R (R Z1650 u16 16) u64 64),(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨bk113.1.1.1.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3260,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3260,Z3260⟩⟩,⟨⟨(R Z962 u23 23),(zp true [11,14,35] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1862 u40 40),(zp false [18,54] [40] 1 0 (by decide)),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2659,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z2659,Z2659⟩,⟨Z3460,(R (zp false [23,39,53] [] 0 0 (by decide)) u40 40),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 21 1 (by decide)),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u1 Z18 1)⟩,⟨(R u84 Z1028 84),(R (R (zp true [11,28,62] [] 0 0 (by decide)) u29 29) u93 93),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨bk45.1.1.2.2.1,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z182,(zb 48 4 (by decide)),Z182,Z182⟩,⟨(R u87 Z1200 87),(zp true [26,31,38] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2874,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u40 40),Z2874,Z2874⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [14,47] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1435 u20 20) u26 26),(zp true [35,55,62] [] 0 0 (by decide)),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R Z3074 u64 64),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3308,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3308,Z3308⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 5 (by decide)),(R (R (zp false [29,33,39] [] 0 0 (by decide)) u40 40) u94 94),bk1.1.2.1.2.1.2⟩,⟨(R u22 Z1096 22),(zp true [11,41,47] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1972,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Z1972,Z1972⟩,⟨Z2763,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2763,Z2763⟩⟩,⟨⟨Z244,(zb 55 3 (by decide)),Z244,Z244⟩,⟨(R u90 Z1283 90),(zp true [26,55,62] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2892,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),Z2892,Z2892⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [28,35] [32] 0 0 (by decide)) u29 29) u93 93),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u90 Z1455 90),(R (zp false [3,39] [40] 1 0 (by decide)) u40 40),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk45.2.1.2.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z776,(R (zp true [7,26,31] [] 0 0 (by decide)) u72 72),Z776,Z776⟩,⟨Z1771,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1771,Z1771⟩,⟨Z2574,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩,⟨Z3339,(zp false [20,53,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 34 5 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.2.2.1.2.2⟩,⟨(R u22 Z1112 22),(R (R (zp true [14,28,41] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R Z2017 u40 40),(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2815,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z321 u23 23),(zb 59 5 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (zp true [28,35,62] [] 0 0 (by decide)) u29 29) u93 93),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z579,(R (R (zp true [28,55] [16] 1 0 (by decide)) u29 29) u93 93),Z579,Z579⟩,⟨(R u87 Z1616 87),(zp false [5,24] [40] 1 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2479,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,⟨Z3211,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,31,55] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.2.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2628,(zp false [5,51,53] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3397,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 41 3 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1183 87),(zp true [14,38,41] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2078,(zp false [30,53] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2840,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (zp true [7,55] [32] 0 1 (by decide)) u72 72),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1398,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u29 29) u93 93),Z1398,Z1398⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z615,(zp true [31,55] [16] 0 0 (by decide)),Z615,Z615⟩,⟨Z1659,(zp false [6,20] [40] 1 0 (by decide)),Z1659,Z1659⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R u126 Z3291 126),(zp false [20,23,51] [] 0 0 (by decide)),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u84 Z970 84),(zp true [11,14,62] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1870,(zp false [20,23] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨(R u84 Z2663 84),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3467,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 23 2 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u40 40),bk65.1.1.1.1.1⟩,⟨(R u84 Z1032 84),(zp true [11,31,59] [] 0 0 (by decide)),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨bk109.1.1.2.1.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z194,(zb 51 2 (by decide)),Z194,Z194⟩,⟨(R u22 Z1217 22),(zp true [26,35,62] [] 0 0 (by decide)),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2175,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z2175,Z2175⟩,⟨Z2878,(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [26,28] [16] 1 0 (by decide)) u29 29) u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1442 90),(zp true [41,47,55] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2312 45),(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3079,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3079,Z3079⟩⟩,⟨⟨Z724,(R (zp true [7,11,37] [] 0 0 (by decide)) u72 72),Z724,Z724⟩,⟨Z1742,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3317,(zp false [20,30,51] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 31 3 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.2⟩,⟨(R u22 Z1100 22),(zp true [11,47,62] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1979,(zp false [24,53] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨(R u126 Z2774 126),(zp false [9,20,23] [] 0 0 (by decide)),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z260,(zb 57 0 (by decide)),Z260,Z260⟩,⟨(R u90 Z1335 90),(R (R (zp true [28,31,38] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [28,37] [32] 0 1 (by decide)) u29 29) u93 93),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u84 Z1459 84),(zp false [3,53] [40] 1 0 (by decide)),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,6,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [17,51,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z809,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),Z809,Z809⟩,⟨Z1778,(zp false [17,20] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3357,(zp false [23,24,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 37 0 (by decide)),(R (zp false [30,33,39] [] 0 0 (by decide)) u40 40),bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1116 22),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨Z2022,(R (R (zp false [29,39] [40] 1 0 (by decide)) u40 40) u94 94),Z2022,Z2022⟩,⟨(R u87 Z2820 87),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z341,(zb 62 0 (by decide)),Z341,Z341⟩,⟨Z1362,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u29 29) u93 93),Z1362,Z1362⟩,⟨(R u107 Z2241 107),(zp false [3,17,33] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2987 90),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z589,(R (R (zp true [28,59] [16] 1 0 (by decide)) u29 29) u93 93),Z589,Z589⟩,⟨Z1625,(zp false [5,30] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2483 u110 110),(zp false [5,17,30] [] 0 0 (by decide)),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R Z3236 u64 64),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1840,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1840,Z1840⟩,⟨Z2642,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),Z2642,Z2642⟩,⟨Z3417,(zp false [23,30,51] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,(zb 44 2 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),Z141⟩,⟨(R u87 Z1187 87),(zp true [14,47,59] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2086,(zp false [33,51] [40] 1 0 (by decide)),Z2086,Z2086⟩,⟨Z2853,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2853,Z2853⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (R (zp true [11,28] [16] 1 0 (by decide)) u29 29) u93 93),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1407,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u29 29) u93 93),Z1407,Z1407⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk107.2.2.2.1.1,(zp false [17,20,27] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [31,59] [16] 1 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1669,(zp false [6,53] [46] 0 1 (by decide)),Z1669,Z1669⟩,⟨bk113.1.1.2.1.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3295,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3295,Z3295⟩⟩,⟨⟨(R u87 Z980 87),(zp true [11,26,38] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1878,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1878,Z1878⟩,⟨(R u84 Z2670 84),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3495,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 24 3 (by decide)),(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.2.2⟩,⟨(R u84 Z1037 84),(zp true [11,35,41] [] 0 0 (by decide)),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1943,(zp false [23,33] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2734,(R (zp false [6,57,63] [] 0 0 (by decide)) u64 64),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 53 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 (R u84 Z1234 84) 87),(zp true [26,38,62] [] 0 0 (by decide)),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2201,(zp false [3,5,20] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2882,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [26,38] [16] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u84 Z1447 84),(zp false [3,18] [40] 1 0 (by decide)),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,39,53] [] 0 0 (by decide)) u40 40),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3091,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R (zp true [7,14,28] [] 0 0 (by decide)) u29 29) u72 72) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1746,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1746,Z1746⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3322,(zp false [20,33,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 33 0 (by decide)),(R (R (zp false [29,39,54] [] 0 0 (by decide)) u40 40) u94 94),bk1.1.2.1.1.2.1⟩,⟨(R u22 Z1104 22),(zp true [14,26,37] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1988,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z1988,Z1988⟩,⟨Z2789,(zp false [9,20,54] [] 0 0 (by decide)),Z2789,Z2789⟩⟩,⟨⟨(R u78 Z291 78),(zb 57 4 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1343 90),(R (R (zp true [28,31,59] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2942,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [28,41] [16] 0 0 (by decide)) u29 29) u93 93),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1582,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u126 Z3186 126),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u78 Z819 78),(R (R (R (zp true [7,28,37] [] 0 0 (by decide)) u29 29) u72 72) u93 93),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1782,(R (zp false [17,29] [40] 0 0 (by decide)) u94 94),Z1782,Z1782⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,30,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3375,(R (zp false [23,27,39] [] 0 0 (by decide)) u40 40),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 37 4 (by decide)),(R (zp false [30,39,54] [] 0 0 (by decide)) u40 40),bk1.2.1.1.2.2.1⟩,⟨(R u87 Z1175 87),(zp true [14,31,41] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2035,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2035,Z2035⟩,⟨Z2827,(R (R (zp false [9,39,63] [] 0 0 (by decide)) u40 40) u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z345 87),(zb 62 4 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1369,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u29 29) u93 93),Z1369,Z1369⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2999,(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z602,(R (R (zp true [28,62] [32] 0 1 (by decide)) u29 29) u93 93),Z602,Z602⟩,⟨Z1636,(zp false [5,51] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3241,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3241,Z3241⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (zp true [7,55,62] [] 0 0 (by decide)) u72 72),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1852,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1852,Z1852⟩,⟨(R Z2651 u20 20),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3434,(zp false [23,33,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,(zb 47 2 (by decide)),(R (R (zp false [39,51,63] [] 0 0 (by decide)) u40 40) u64 64),Z159⟩,⟨(R u87 Z1191 87),(R (R (zp true [26,28,37] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2097 u72 72),(R (zp false [39,51] [40] 1 0 (by decide)) u40 40),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,35] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1411,(zp true [31,38,59] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [37,47] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1673 u94 94),(zp false [9,23] [40] 1 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3299,(zp false [20,27,53] [] 0 0 (by decide)),Z3299,Z3299⟩⟩,⟨⟨(R u84 Z1018 84),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u29 29) u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1882,(zp false [20,33] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R u84 Z2674 84),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3501,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R u84 Z1024 84),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u29 29) u93 93),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1888,(zp false [20,54] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨bk49.2.2.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z176,(zb 48 0 (by decide)),Z176,Z176⟩,⟨(R u87 Z1197 87),(R (R (zp true [26,28,59] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [39,63] [40] 1 0 (by decide)) u40 40) u64 64),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2870,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Z2870,Z2870⟩⟩,⟨⟨Z474,(zp true [14,31] [16] 1 0 (by decide)),Z474,Z474⟩,⟨Z1423,(zp true [31,55,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3061,(R (zp false [17,23,39] [] 0 0 (by decide)) u40 40),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z702 78),(zp true [47,59] [32] 0 1 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1678,(zp false [9,51] [40] 1 0 (by decide)),Z1678,Z1678⟩,⟨bk49.1.2.2.1.1,(zp false [5,23,27] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨(R u126 Z3305 126),(R (R (zp false [20,29,39] [] 0 0 (by decide)) u40 40) u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 27 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨Z1042,(zp true [11,38,41] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R Z1967 u40 40),(zp false [23,53] [46] 0 1 (by decide)),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u22 Z2750 22),(zp false [9,17,20] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R Z1276 u26 26) u29 29),(zp true [26,47,55] [] 0 0 (by decide)),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R Z2206 u110 110),(R (zp false [3,5,39] [] 0 0 (by decide)) u40 40),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2888,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z2888,Z2888⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [28,31] [32] 0 1 (by decide)) u29 29) u93 93),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u90 Z1452 90),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3103,(zp false [17,30,53] [] 0 0 (by decide)),Z3103,Z3103⟩⟩,⟨⟨Z773,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),Z773,Z773⟩,⟨Z1756,(R (zp false [15,53] [40] 0 0 (by decide)) u16 16),Z1756,Z1756⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3327,(R (R (zp false [20,39,63] [] 0 0 (by decide)) u40 40) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 33 5 (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.2.2.1.2.1⟩,⟨(R u22 Z1109 22),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z1995 u110 110),(zp false [27,53] [40] 1 0 (by decide)),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R Z2809 u23 23),(zp false [9,23,57] [] 0 0 (by decide)),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z305,(m.conC 8 (by decide)),Z305,Z305⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (zp true [28,35,47] [] 0 0 (by decide)) u29 29) u93 93),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z565,(R (R (zp true [28,47] [32] 0 0 (by decide)) u29 29) u93 93),Z565,Z565⟩,⟨(R u87 Z1606 87),(zp false [5,20] [46] 0 1 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u29 29) u72 72) u93 93),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,30] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u40 40),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3393,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 38 5 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1180 87),(zp true [14,35,59] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2048,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),Z2048,Z2048⟩,⟨(R u87 Z2832 87),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z359,(R (R (R (zp true [7,28] [32] 0 1 (by decide)) u29 29) u72 72) u93 93),Z359,Z359⟩,⟨Z1387,(R (R (zp true [28,41,59] [] 0 0 (by decide)) u29 29) u93 93),Z1387,Z1387⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk43.2.2.2.1.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z612,(zp true [31,38] [32] 0 1 (by decide)),Z612,Z612⟩,⟨(R (R Z1651 u16 16) u64 64),(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,18,27] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3261,(zp false [20,23,30] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(zp true [11,14,37] [] 0 0 (by decide)),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R Z1863 u40 40),(zp false [18,57] [40] 1 0 (by decide)),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2660,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2660,Z2660⟩,⟨Z3463,(R (zp false [23,39,57] [] 0 0 (by decide)) u40 40),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 21 2 (by decide)),(R (zp false [27,33,39] [] 0 0 (by decide)) u40 40),bk65.1.1.1.1.2.1⟩,⟨(R u84 Z1029 84),(zp true [11,31,37] [] 0 0 (by decide)),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨bk45.1.2.1.1.1,(zp false [23,24] [40] 1 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u84 Z183 84),(zb 48 5 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1201,(zp true [26,35,41] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2875,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z486 78),(zp true [14,59] [16] 1 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1437 u20 20) u26 26),(zp true [37,47,59] [] 0 0 (by decide)),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3075 u64 64),(zp false [17,27,53] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,23,39] [] 0 0 (by decide)) u40 40),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3309,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 31 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨(R u22 Z1097 22),(zp true [11,41,55] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1973,(zp false [24,27] [40] 1 0 (by decide)),Z1973,Z1973⟩,⟨(R u126 Z2768 126),(R (zp false [9,18,39] [] 0 0 (by decide)) u40 40),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z247,(m.conC 9 (by decide)),Z247,Z247⟩,⟨(R u90 Z1284 90),(zp true [26,59,62] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.2.1.1.1.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨Z2893,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z2893,Z2893⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [28,35] [32] 0 1 (by decide)) u29 29) u93 93),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u84 Z1456 84),(R (zp false [3,39] [46] 0 0 (by decide)) u40 40),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [17,39,51] [] 0 0 (by decide)) u40 40),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z804 78),(R (zp true [7,26,37] [] 0 0 (by decide)) u72 72),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1772,(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),Z1772,Z1772⟩,⟨Z2575,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩,⟨Z3351,(zp false [20,53,57] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 35 0 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1113 22),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z2018 u40 40),(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u87 Z2817 87),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z323 u23 23),(m.conC 0 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (zp true [28,37,41] [] 0 0 (by decide)) u29 29) u93 93),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u126 Z2983 126),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [28,55] [32] 0 0 (by decide)) u29 29) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1617,(zp false [5,27] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨Z2480,(zp false [5,17,20] [] 0 0 (by decide)),Z2480,Z2480⟩,⟨(R Z3232 u64 64),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,31,59] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.2.1.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2633,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z2633,Z2633⟩,⟨Z3399,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 41 4 (by decide)),(R (zp false [33,39,51] [] 0 0 (by decide)) u40 40),bk65.2.1.1.1.2.1⟩,⟨(R u87 Z1184 87),(zp true [14,41,47] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2080,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),Z2080,Z2080⟩,⟨Z2841,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(zp true [11,26] [16] 1 0 (by decide)),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1399,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u29 29) u93 93),Z1399,Z1399⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,18,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z616,(zp true [31,55] [16] 1 0 (by decide)),Z616,Z616⟩,⟨Z1660,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1660,Z1660⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R u126 Z3292 126),(zp false [20,23,53] [] 0 0 (by decide)),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u84 Z971 84),(R (R (zp true [11,26,28] [] 0 0 (by decide)) u29 29) u93 93),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1874,(zp false [20,24] [40] 1 0 (by decide)),Z1874,Z1874⟩,⟨(R u84 Z2664 84),(zp false [6,17,30] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3488,(zp false [23,53,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 24 0 (by decide)),(R (R (zp false [27,39,63] [] 0 0 (by decide)) u40 40) u64 64),bk65.1.1.1.1.2.2⟩,⟨(R u84 Z1033 84),(zp true [11,31,62] [] 0 0 (by decide)),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [6,39,54] [] 0 0 (by decide)) u40 40),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 51 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1221,(zp true [26,37,55] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z2176,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z2176,Z2176⟩,⟨Z2879,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (zp true [26,28] [32] 0 0 (by decide)) u29 29) u93 93),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1443 90),(zp true [41,47,59] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,33,39] [] 0 0 (by decide)) u40 40),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3082,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u40 40) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1743,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1743,Z1743⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3318,(zp false [20,30,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 31 4 (by decide)),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.2.2.1.1⟩,⟨(R u22 Z1101 22),(zp true [11,59,62] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1981,(zp false [24,57] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨(R u126 Z2777 126),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u22 Z263 22),(zb 57 1 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u90 Z1337 90),(R (R (zp true [28,31,41] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2225 43),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [28,38] [16] 0 0 (by decide)) u29 29) u93 93),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1572,(zp false [3,57] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z810,(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),Z810,Z810⟩,⟨Z1779,(zp false [17,23] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk49.2.1.1.1.1,(zp false [5,30,33] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3359,(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 37 1 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u22 Z1118 22),(zp true [14,31,35] [] 0 0 (by decide)),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2025,(R (R (zp false [29,39] [46] 0 1 (by decide)) u40 40) u94 94),Z2025,Z2025⟩,⟨Z2821,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z342 87),(m.conC 6 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1365,(R (R (zp true [28,37,62] [] 0 0 (by decide)) u29 29) u93 93),Z1365,Z1365⟩,⟨Z2242,(R (zp false [3,17,39] [] 0 0 (by decide)) u40 40),Z2242,Z2242⟩,⟨(R u126 Z2989 126),(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [28,59] [32] 0 0 (by decide)) u29 29) u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1626,(zp false [5,30] [46] 0 1 (by decide)),Z1626,Z1626⟩,⟨(R Z2484 u110 110),(zp false [5,17,33] [] 0 0 (by decide)),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3237,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (zp true [7,37,47] [] 0 0 (by decide)) u72 72),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1841,(zp false [18,20] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨Z2645,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),Z2645,Z2645⟩,⟨Z3418,(zp false [23,30,53] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,(m.conC 4 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z146⟩,⟨(R u87 Z1188 87),(zp true [14,55,59] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2087,(zp false [33,53] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨(R (R Z2861 u40 40) u64 64),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [11,28] [32] 0 0 (by decide)) u29 29) u93 93),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1408,(zp true [31,35,41] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [31,59] [32] 0 1 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1670,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),Z1670,Z1670⟩,⟨bk113.1.2.1.1.1,(zp false [5,20,33] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3296,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),Z3296,Z3296⟩⟩,⟨⟨Z982,(zp true [11,26,41] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1879,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1879,Z1879⟩,⟨Z2671,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2671,Z2671⟩,⟨Z3496,(R (R (zp false [24,29,39] [] 0 0 (by decide)) u40 40) u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 26 0 (by decide)),(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.1⟩,⟨(R u84 Z1038 84),(zp true [11,35,47] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1962,(R (zp false [23,39] [40] 1 0 (by decide)) u40 40),Z1962,Z1962⟩,⟨Z2737,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2737,Z2737⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 54 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u87 Z1236 87),(zp true [26,41,47] [] 0 0 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2202 u110 110),(zp false [3,5,23] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2883,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z503 78),(zp true [26,38] [32] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u84 Z1448 84),(zp false [3,20] [40] 1 0 (by decide)),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,39,54] [] 0 0 (by decide)) u40 40),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3099,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z752,(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),Z752,Z752⟩,⟨Z1748,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z1748,Z1748⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3323,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 33 1 (by decide)),(R (R (R (zp false [29,39,63] [] 0 0 (by decide)) u40 40) u64 64) u94 94),bk65.1.2.1.2.1.2⟩,⟨(R u22 Z1105 22),(zp true [14,26,41] [] 0 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z1990 u110 110),(zp false [27,30] [46] 0 1 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2792,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2792,Z2792⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(m.conC 2 (by decide)),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1347 90),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2946,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [28,41] [32] 0 0 (by decide)) u29 29) u93 93),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1591,(zp false [5,17] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨Z2435,(R (zp false [5,9,39] [] 0 0 (by decide)) u40 40),Z2435,Z2435⟩,⟨(R u126 Z3189 126),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z822,(R (R (R (zp true [7,28,38] [] 0 0 (by decide)) u29 29) u72 72) u93 93),Z822,Z822⟩,⟨Z1784,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1784,Z1784⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3382,(zp false [23,27,53] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 38 0 (by decide)),(R (zp false [30,39,57] [] 0 0 (by decide)) u40 40),bk1.2.1.1.1.2.2⟩,⟨(R u87 Z1176 87),(zp true [14,31,47] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2043,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2043,Z2043⟩,⟨(R u87 Z2828 87),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z346 87),(zb 62 5 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1371,(R (R (zp true [28,38,59] [] 0 0 (by decide)) u29 29) u93 93),Z1371,Z1371⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,18,39] [] 0 0 (by decide)) u40 40),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk43.2.2.2.2.1.1,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u40 40),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z603,(zp true [31,35] [16] 1 0 (by decide)),Z603,Z603⟩,⟨(R Z1647 u64 64),(zp false [5,53] [40] 1 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3246,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1853,(zp false [18,30] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨(R Z2652 u20 20),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3436,(zp false [23,33,53] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 47 3 (by decide)),(R (R (zp false [39,53,63] [] 0 0 (by decide)) u40 40) u64 64),(R Z162 u20 20)⟩,⟨(R u87 Z1193 87),(R (R (zp true [26,28,38] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2098 u72 72),(R (zp false [39,53] [40] 1 0 (by decide)) u40 40),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,47] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1412,(zp true [31,41,47] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.2.1.1.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u40 40),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3047,(zp false [17,20,53] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [41,47] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1674 u94 94),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨bk113.1.1.1.1.1,(zp false [5,20,54] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R u126 Z3301 126),(zp false [20,27,54] [] 0 0 (by decide)),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (zp true [11,28,35] [] 0 0 (by decide)) u29 29) u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1884,(R (zp false [20,39] [40] 1 0 (by decide)) u40 40),Z1884,Z1884⟩,⟨Z2675,(R (zp false [6,23,39] [] 0 0 (by decide)) u40 40),Z2675,Z2675⟩,⟨Z3503,(R (zp false [24,39,53] [] 0 0 (by decide)) u40 40),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 2 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨(R u84 Z1026 84),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u29 29) u93 93),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1889,(zp false [20,57] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u40 40) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u84 Z177 84),(zb 48 1 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1198 87),(R (R (zp true [26,28,62] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [51,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2871,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [14,31] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1432,(zp true [35,41,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3067,(zp false [17,23,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z708 78),(zp true [55,59] [32] 0 1 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [9,53] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨(R u126 Z3306 126),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 27 1 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(zp true [11,38,47] [] 0 0 (by decide)),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R Z1969 u40 40),(zp false [23,57] [40] 1 0 (by decide)),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R Z2755 u62 62),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1278 u26 26),(zp true [26,47,59] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,5,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2889,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2889,Z2889⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [28,35] [16] 0 0 (by decide)) u29 29) u93 93),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u90 (R u84 Z1453 84) 90),(zp false [3,30] [46] 0 1 (by decide)),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3104,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),Z3104,Z3104⟩⟩,⟨⟨Z774,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),Z774,Z774⟩,⟨Z1768,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1768,Z1768⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3328,(zp false [20,51,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 34 0 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.2⟩,⟨(R u22 Z1110 22),(R (R (zp true [14,28,35] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1996,(zp false [27,57] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2810 u23 23),(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z309,(zb 59 3 (by decide)),Z309,Z309⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u29 29) u93 93),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z568,(R (R (zp true [28,47] [32] 0 1 (by decide)) u29 29) u93 93),Z568,Z568⟩,⟨(R u87 Z1607 87),(zp false [5,23] [40] 1 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (zp false [18,23,39] [] 0 0 (by decide)) u40 40),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [7,28,62] [] 0 0 (by decide)) u29 29) u72 72) u93 93),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [17,39] [40] 1 0 (by decide)) u40 40),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u40 40),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3394,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u40 40) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 41 0 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R u87 Z1181 87),(zp true [14,37,55] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2076,(R (zp false [30,39] [46] 0 1 (by decide)) u40 40),Z2076,Z2076⟩,⟨(R u87 Z2833 87),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z365,(R (zp true [7,31] [16] 1 0 (by decide)) u72 72),Z365,Z365⟩,⟨Z1388,(R (R (zp true [28,41,62] [] 0 0 (by decide)) u29 29) u93 93),Z1388,Z1388⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,20,39] [] 0 0 (by decide)) u40 40),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z613,(zp true [31,41] [16] 1 0 (by decide)),Z613,Z613⟩,⟨Z1657,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1657,Z1657⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3262,(zp false [20,23,33] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(zp true [11,14,41] [] 0 0 (by decide)),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1864,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),Z1864,Z1864⟩,⟨(R u84 Z2661 84),(R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3464,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u40 40) u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 21 4 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.1⟩,⟨(R u84 Z1030 84),(zp true [11,31,41] [] 0 0 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨bk109.1.1.2.1.1,(zp false [23,27] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u84 Z187 84),(zb 51 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u22 Z1215 22),(zp true [26,35,47] [] 0 0 (by decide)),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2155,(zp false [53,54] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z2876,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [14,59] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1440 90),(zp true [37,55,62] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u40 40),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3077 u64 64),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R (zp true [7,11,28] [] 0 0 (by decide)) u29 29) u72 72) u93 93),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3310,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 31 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨(R u22 Z1098 22),(zp true [11,41,59] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1975,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1975,Z1975⟩,⟨(R u126 Z2771 126),(zp false [9,18,51] [] 0 0 (by decide)),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u22 Z250 22),(zb 55 4 (by decide)),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u90 Z1290 90),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [28,37] [16] 0 0 (by decide)) u29 29) u93 93),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u84 Z1457 84),(R (zp false [3,39] [46] 0 1 (by decide)) u40 40),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,6,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [17,39,53] [] 0 0 (by decide)) u40 40),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R u78 Z806 78),(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1774,(zp false [17,18] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3352,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 35 2 (by decide)),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.2.1.1.2.1⟩,⟨(R u22 Z1114 22),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z2020 u40 40),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2818,(R (R (zp false [9,29,39] [] 0 0 (by decide)) u40 40) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R Z326 u23 23),(m.conC 1 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1360,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u29 29) u93 93),Z1360,Z1360⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u126 Z2984 126),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [28,55] [32] 0 1 (by decide)) u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2481,(zp false [5,17,23] [] 0 0 (by decide)),Z2481,Z2481⟩,⟨(R Z3234 u64 64),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1833,(zp false [17,54] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨Z2636,(zp false [5,53,57] [] 0 0 (by decide)),Z2636,Z2636⟩,⟨Z3412,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 42 0 (by decide)),(R (zp false [33,39,53] [] 0 0 (by decide)) u40 40),bk65.2.1.1.1.2.2⟩,⟨(R u87 Z1185 87),(zp true [14,41,55] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2081,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z2081,Z2081⟩,⟨Z2844,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(zp true [11,26] [32] 0 1 (by decide)),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1403,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u29 29) u93 93),Z1403,Z1403⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,23,33] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z617,(zp true [31,55] [32] 0 0 (by decide)),Z617,Z617⟩,⟨Z1661,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1661,Z1661⟩,⟨bk113.1.1.2.2.1,(zp false [5,20,27] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R u126 Z3293 126),(zp false [20,23,57] [] 0 0 (by decide)),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u84 Z972 84),(zp true [11,26,35] [] 0 0 (by decide)),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1875,(zp false [20,27] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2665,(zp false [6,17,53] [] 0 0 (by decide)),Z2665,Z2665⟩,⟨Z3489,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 24 1 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.1⟩,⟨(R u84 Z1034 84),(zp true [11,35,37] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨bk109.1.1.2.2.2.1,(zp false [23,30] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [6,39,63] [] 0 0 (by decide)) u40 40) u64 64),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 51 5 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R Z1226 u20 20) u23 23),(zp true [26,37,62] [] 0 0 (by decide)),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2177,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z2177,Z2177⟩,⟨Z2880,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [26,28] [32] 0 1 (by decide)) u29 29) u93 93),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u84 Z1444 84),(zp true [41,55,59] [] 0 0 (by decide)),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3089,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3089,Z3089⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1744,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Z1744,Z1744⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3319,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 31 5 (by decide)),(R (R (zp false [29,39,51] [] 0 0 (by decide)) u40 40) u94 94),bk1.1.2.2.1.2.2⟩,⟨(R u22 Z1102 22),(R (R (zp true [14,26,28] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1982,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z1982,Z1982⟩,⟨(R Z2783 u86 86),(R (zp false [9,20,39] [] 0 0 (by decide)) u40 40),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z269 u14 14),(zb 57 2 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 Z1341 90),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,9,39] [] 0 0 (by decide)) u40 40),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk113.2.2.2.2.2.1,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u40 40),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [28,38] [16] 1 0 (by decide)) u29 29) u93 93),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1578,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),Z1578,Z1578⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,9,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z815 78),(R (R (R (zp true [7,28,31] [] 0 0 (by decide)) u29 29) u72 72) u93 93),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1780,(zp false [17,23] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,30,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3372,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 37 2 (by decide)),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.2.1⟩,⟨(R u22 Z1119 22),(zp true [14,31,37] [] 0 0 (by decide)),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z2029,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2029,Z2029⟩,⟨(R u87 Z2822 87),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z343 87),(zb 62 2 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1366,(R (R (zp true [28,38,41] [] 0 0 (by decide)) u29 29) u93 93),Z1366,Z1366⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u40 40),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [28,59] [32] 0 1 (by decide)) u29 29) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1627,(zp false [5,33] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨(R Z2485 u110 110),(R (zp false [5,17,39] [] 0 0 (by decide)) u40 40),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3238,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3238,Z3238⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1847,(zp false [18,23] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨Z2649,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2649,Z2649⟩,⟨Z3420,(zp false [23,30,54] [] 0 0 (by decide)),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z152,(zb 47 0 (by decide)),(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),Z152⟩,⟨(R u87 Z1189 87),(R (R (zp true [26,28,31] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2089,(zp false [33,57] [40] 1 0 (by decide)),Z2089,Z2089⟩,⟨(R Z2863 u40 40),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [11,28] [32] 0 1 (by decide)) u29 29) u93 93),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1409,(zp true [31,37,55] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [35,47] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1671,(zp false [9,18] [40] 1 0 (by decide)),Z1671,Z1671⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u40 40),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3297,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3297,Z3297⟩⟩,⟨⟨(R u84 Z1016 84),(zp true [11,26,59] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1880,(zp false [20,30] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R u84 Z2672 84),(R (zp false [6,20,39] [] 0 0 (by decide)) u40 40),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3498,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 1 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨(R u84 Z1039 84),(zp true [11,35,59] [] 0 0 (by decide)),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1964 u40 40),(R (zp false [23,39] [46] 0 1 (by decide)) u40 40),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u22 Z2738 22),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 54 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u84 Z1245 84),(zp true [26,41,55] [] 0 0 (by decide)),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2203 u110 110),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2884,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u40 40),Z2884,Z2884⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [26,47] [16] 1 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1449,(zp false [3,23] [40] 1 0 (by decide)),Z1449,Z1449⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,39,57] [] 0 0 (by decide)) u40 40),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3100,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3100,Z3100⟩⟩,⟨⟨Z753,(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),Z753,Z753⟩,⟨Z1749,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1749,Z1749⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,27,39] [] 0 0 (by decide)) u40 40),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3324,(R (zp false [20,39,51] [] 0 0 (by decide)) u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 2 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨(R u22 Z1106 22),(zp true [14,26,47] [] 0 0 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1991 u110 110),(zp false [27,33] [40] 1 0 (by decide)),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2795,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z300,(zb 59 0 (by decide)),Z300,Z300⟩,⟨(R u90 Z1348 90),(R (R (zp true [28,35,37] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2949,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z2949,Z2949⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [28,41] [32] 0 1 (by decide)) u29 29) u93 93),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u87 Z1603 87),(zp false [5,17] [46] 0 1 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u126 Z3195 126),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z828 u72 72),(R (R (R (zp true [7,28,41] [] 0 0 (by decide)) u29 29) u72 72) u93 93),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [17,29] [46] 0 0 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u40 40),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3385,(zp false [23,27,57] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 38 1 (by decide)),(R (R (zp false [30,39,63] [] 0 0 (by decide)) u40 40) u64 64),bk65.2.1.2.1.2.2⟩,⟨(R u87 Z1177 87),(zp true [14,31,55] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2044,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2044,Z2044⟩,⟨(R u87 Z2829 87),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [28] [16,32] 0 1 (by decide)) u29 29) u93 93),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1383,(R (R (zp true [28,38,62] [] 0 0 (by decide)) u29 29) u93 93),Z1383,Z1383⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u40 40),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z608,(zp true [31,35] [32] 0 1 (by decide)),Z608,Z608⟩,⟨(R (R Z1648 u16 16) u64 64),(zp false [5,53] [46] 0 1 (by decide)),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3250,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z3250,Z3250⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R (zp true [11,14,28] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1858 u40 40),(zp false [18,51] [40] 1 0 (by decide)),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2653 u20 20),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3437,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 47 4 (by decide)),(R (R (zp false [39,57,63] [] 0 0 (by decide)) u40 40) u64 64),(R Z164 u20 20)⟩,⟨(R u87 Z1194 87),(R (R (zp true [26,28,41] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2099 u72 72),(R (zp false [39,53] [46] 0 1 (by decide)) u40 40),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2867,(R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64),Z2867,Z2867⟩⟩,⟨⟨Z455,(zp true [11,47] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1413,(zp true [31,41,55] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2294,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2294,Z2294⟩,⟨Z3052,(zp false [17,20,54] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [41,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1675 u94 94),(zp false [9,30] [46] 0 1 (by decide)),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2521 113),(zp false [5,20,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u126 Z3302 126),(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R (zp true [11,28,37] [] 0 0 (by decide)) u29 29) u93 93),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1885,(R (zp false [20,39] [46] 0 1 (by decide)) u40 40),Z1885,Z1885⟩,⟨Z2681,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩,⟨Z3505,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
