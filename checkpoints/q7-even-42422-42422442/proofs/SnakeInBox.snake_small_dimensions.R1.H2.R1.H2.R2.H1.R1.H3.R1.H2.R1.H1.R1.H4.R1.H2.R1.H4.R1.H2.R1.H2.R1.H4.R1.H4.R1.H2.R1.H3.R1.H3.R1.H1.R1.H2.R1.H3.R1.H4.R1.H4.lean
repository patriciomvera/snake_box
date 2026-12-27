import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s25439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878288798956634136) (lf 57349) (lf 57349)) (node (lf 2751766537) (lf 810740295393411100) (lf 2751766537) (lf 2751766537)) (node (lf 15906480331) (lf 134154579509304) (lf 15906480331) (lf 15906480331)) (node (lf 131407411798191) (lf 9445804926912800079934) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 92919001391241) (lf 92369916493864) (lf 92919001391241) (lf 92919001391241)) (node (lf 335889) (lf 6715371534432717832222) (lf 335889) (lf 335889)) (node (lf 9002984002601856041108) (lf 8707709957593427836942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543)) (node (node (lf 114358941237384) (lf 6198817656675055681552) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772715033) (lf 7527082322370501181480) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369933) (lf 9445498667844487168036) (lf 8389369933) (lf 8389369933)) (lf 70926889590897)) (node (node (lf 4228112399) (lf 9371702677753190219800) (lf 4228112399) (lf 4228112399)) (node (lf 17181425852) (lf 122604673761288) (lf 17181425852) (lf 17181425852)) (node (lf 108807751488355205487820872) (lf 7674692304856976687146) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3342661))) (node (node (node (lf 1597587) (lf 1144003925751349272) (lf 1597587) (lf 1597587)) (node (lf 127554691563656) (lf 1116988373152940060) (lf 127554691563656) (lf 127554691563656)) (node (lf 8781650092566125297862) (lf 1062972121565462608) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129722695761)) (node (node (lf 10403045515) (lf 100066497888310) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864371) (lf 783713204902936606) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023623) (lf 9002749779680795328532) (lf 2023623) (lf 2023623)) (lf 66528306077753)) (node (node (lf 117110136283283) (lf 9371729694952907980816) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685041819) (lf 810743598760230958) (lf 12685041819) (lf 12685041819)) (node (lf 1876163) (lf 1098968476816965668) (lf 1876163) (lf 1876163)) (lf 3326217)) (node (node (lf 303139) (lf 810731504132325400) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 950357388916310052) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789159081) (lf 9002947950159027896362) (lf 132506789159081) (lf 132506789159081)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 116561319460892) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1080963973643681820) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 6936714436824497684488) (lf 7583965201) (lf 7583965201)) (lf 1085498367919587536)) (node (node (lf 81604190059559036492267526) (lf 1144046257687216240) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025196665124454420) (lf 9371765731446508404766) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711885001) (lf 9445534687845413175316) (lf 16711885001) (lf 16711885001)) (lf 2056315)) (node (node (lf 10268893319) (lf 711652306021744664) (lf 10268893319) (lf 10268893319)) (node (lf 8389107765) (lf 927840487606960180) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 8707800041680603316260) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 1026913085091496068) (lf 8855355973274968883224) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874311) (lf 122606687027238) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250155) (lf 8707709977384637136946) (lf 16846250155) (lf 16846250155)) (lf 3277173))) (node (node (node (lf 1122313) (lf 918841536971112478) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 954876376337989660) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728707) (lf 9445795890026731372552) (lf 1728707) (lf 1728707)) (lf 68727329300565)) (node (node (lf 113811198828687) (lf 9150269686876188377104) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772796967) (lf 8855392005370522796062) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056415) (lf 7010510435711887654948) (lf 2056415) (lf 2056415)) (lf 14093889002893577470014)) (node (node (lf 119307280490633) (lf 6715326495137909162008) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292319) (lf 8855365006862502707272) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 7674692302657953431590) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 127005338427527) (lf 1116976278794076184) (lf 127005338427527) (lf 127005338427527)) (node (lf 8560226109437932765320) (lf 1071972721200316458) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574827) (lf 1071986461069115448) (lf 69826572574827) (lf 69826572574827)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 819744752580083736) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 927833887449874460) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738501) (lf 950373883201585212) (lf 14832738501) (lf 14832738501)) (node (lf 140203773255855) (lf 9445777915210640457808) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6198790635083801870468) (lf 900827139535339566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466419) (lf 7822176178857304195102) (lf 1466419) (lf 1466419)) (node (lf 974919) (lf 8781587005880947834894) (lf 974919) (lf 974919)) (lf 16712130803)) (node (node (lf 12013707411) (lf 7379409277394614468624) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 918826691282436136) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832795852) (lf 7674647265562168016932) (lf 14832795852) (lf 14832795852)) (lf 141304358969585)) (node (node (lf 999903581552459926) (lf 7822203197156533583896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 950352989393338382) (lf 565315) (lf 565315)) (node (lf 108807751488355205487591464) (lf 9002857878166480322602) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359055))) (node (node (node (lf 2483101701) (lf 92369915805724) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 900818886352863260) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092016033906830) (lf 1099008065611399276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584161873)) (node (node (lf 13758505099) (lf 1080973874818842696) (lf 13758505099) (lf 13758505099)) (node (lf 64324987412517) (lf 7527082316872943042590) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 6567806583544469602324) (lf 1777753) (lf 1777753)) (lf 113643749955258445145505848)) (node (node (lf 117110136283269) (lf 9150404794865009737744) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819259563) (lf 9372026949020989390894) (lf 12819259563) (lf 12819259563)) (node (lf 1892547) (lf 8707709969688055742500) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 1351843) (lf 7822239225953552613400) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 950362886474530852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8855486620552901755048) (lf 9445777894319919530026) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473761))) (node (node (node (lf 2617319431) (lf 10939760668) (lf 2617319431) (lf 2617319431)) (node (lf 7449468971) (lf 918844280247222300) (lf 7449468971) (lf 7449468971)) (node (lf 114912858316945) (lf 747672308692598792) (lf 114912858316945) (lf 114912858316945)) (lf 7852679219)) (node (node (lf 96216999387275) (lf 139651063988348) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322573477) (lf 9150485867354883948574) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007709) (lf 1098959680723943444) (lf 1007709) (lf 1007709)) (lf 2089211)) (node (node (lf 10671546503) (lf 819738698689249304) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 9150666023434607001652) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 9003074047650059616292) (lf 6778560549) (lf 6778560549)) (lf 3260711)) (node (node (lf 30239724216359) (lf 7822347312344609701912) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 1062965521677123622) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 9445831941913494585394) (lf 68727060930637) (lf 68727060930637)) (lf 3424633))) (node (node (node (lf 79791760605869320014209030) (lf 1080953531370700830) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 131404458746023) (lf 1080980466318344220) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135043605) (lf 6272631653468280750094) (lf 64327135043605) (lf 64327135043605)) (lf 136905641320629)) (node (node (lf 7600842271574581174406) (lf 756683904920027152) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93696104730989123407757334) (lf 9150666011339979096094) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 8781397866791225835556) (lf 1728667) (lf 1728667)) (lf 141304358953151)) (node (node (lf 972861642219094152) (lf 7822131139562495524888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325151) (lf 9150666041026793046100) (lf 17114325151) (lf 17114325151)) (node (lf 16577798375) (lf 801734195918815274) (lf 16577798375) (lf 16577798375)) (lf 3211577)) (node (node (lf 8486285992611741450374) (lf 783713199668314140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 1153037514493132842) (lf 5302231115) (lf 5302231115)) (node (lf 69826438094895) (lf 8707746011679214305340) (lf 69826438094895) (lf 69826438094895)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 927848735823216664) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 92367298560028) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806791) (lf 1062965523153518652) (lf 61028331806791) (lf 61028331806791)) (node (lf 9372026984762365821102) (lf 8781713156148537688168) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7379454317793767399558) (lf 107214061666350) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16308936883) (lf 9371702681051725103134) (lf 16308936883) (lf 16308936883)) (node (lf 1777863) (lf 6567779561946705330196) (lf 1777863) (lf 1777863)) (lf 17114783987)) (node (node (lf 46731190542357) (lf 8855148803294062952464) (lf 46731190542357) (lf 46731190542357)) (node (lf 94300641405253634983526424) (lf 9150666016837537234984) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1056849) (lf 9445534696641506197540) (lf 1056849) (lf 1056849)) (lf 141304291852528)) (node (node (lf 2080612377) (lf 9371729699350954491928) (lf 2080612377) (lf 2080612377)) (node (lf 1613893) (lf 950349691261059092) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 8560145027595900534826) (lf 136904835915945) (lf 136904835915945)) (lf 3375445))) (node (node (node (lf 4630814725) (lf 98966985670684) (lf 4630814725) (lf 4630814725)) (node (lf 499755) (lf 1080962874132037660) (lf 499755) (lf 499755)) (node (lf 5436465225) (lf 6051198663690790535176) (lf 5436465225) (lf 5436465225)) (lf 141303419363565)) (node (node (lf 13691388042) (lf 112163273277516) (lf 13691388042) (lf 13691388042)) (node (lf 64325524332597) (lf 9150395795362336374814) (lf 64325524332597) (lf 64325524332597)) (node (lf 729161) (lf 7674611227969055965204) (lf 729161) (lf 729161)) (lf 141303956283625)) (node (node (lf 7822230218758660702340) (lf 900799098633388048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16845791403) (lf 8855256909476329340980) (lf 16845791403) (lf 16845791403)) (node (lf 1925283) (lf 8707718976887310499876) (lf 1925283) (lf 1925283)) (lf 3391773)) (node (node (lf 1351717) (lf 9371765728147973521432) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 1044957720103157796) (lf 13893181639) (lf 13893181639)) (node (lf 7449960491) (lf 9445804915917683802154) (lf 7449960491) (lf 7449960491)) (lf 3211625))) (node (node (node (lf 11208302727) (lf 878294296917508126) (lf 11208302727) (lf 11208302727)) (node (lf 4228243471) (lf 1117002666804314140) (lf 4228243471) (lf 4228243471)) (node (lf 114912724066449) (lf 765686707202113544) (lf 114912724066449) (lf 114912724066449)) (lf 16577880243)) (node (node (lf 113809185431687) (lf 6420151563962208682000) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702859460757) (lf 8855355976573503766558) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007691) (lf 9002866873271107174420) (lf 1007691) (lf 1007691)) (lf 68727329366077)) (node (node (lf 1253401) (lf 954846689523630104) (lf 1253401) (lf 1253401)) (node (lf 69823216607263) (lf 9372062981116543303732) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638241445) (lf 8707628905994274553894) (lf 15638241445) (lf 15638241445)) (lf 3522861)) (node (node (lf 88859811120682653817520134) (lf 9371873814539030609944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 950362886877184042) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389501005) (lf 1098981670956531768) (lf 8389501005) (lf 8389501005)) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 89620801880094) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071961176664260774) (lf 1117024657037197340) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307415701) (lf 8781388847497343172622) (lf 119311307415701) (lf 119311307415701)) (lf 136905641074869)) (node (node (lf 139279) (lf 900799095143366672) (lf 139279) (lf 139279)) (node (lf 1107989974220161190) (lf 9372062969021915398174) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956932425629850) (lf 765702100364902436) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099197104318)) (node (node (lf 10671579275) (lf 9371657641756916432920) (lf 10671579275) (lf 10671579275)) (node (lf 12819226783) (lf 9372062998708729348180) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 846770192461004842) (lf 16040911015) (lf 16040911015)) (lf 3162431)) (node (node (lf 2751782949) (lf 918821190502694940) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 950362887414054962) (lf 13893197963) (lf 13893197963)) (node (lf 140203907735783) (lf 9002947960054632546364) (lf 140203907735783) (lf 140203907735783)) (lf 107212047613968)))) (node (node (node (node (lf 1204363) (lf 1080971123154092056) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 918829986595848220) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920481182758551566) (lf 1004417078864248894) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211053) (lf 9445831973799331790956) (lf 7584211053) (lf 7584211053))) (node (node (lf 1171595) (lf 1116999922052169780) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 7600842271570151194654) (lf 1482805) (lf 1482805)) (node (lf 2023635) (lf 7231862348601457147924) (lf 2023635) (lf 2023635)) (lf 16577781943)) (node (node (lf 83417800140907063963435012) (lf 6641584550441164013584) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819341483) (lf 9372062974519473537064) (lf 12819341483) (lf 12819341483)) (node (lf 106994141370981130044981282) (lf 936838887815708708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 253969) (lf 7600869289869380583448) (lf 253969) (lf 253969)) (node (lf 97926681115943859833552900) (lf 1153037513016737812) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835899561) (lf 7674728333653995716650) (lf 136904835899561) (lf 136904835899561)) (lf 3539285))) (node (node (node (lf 13221568645) (lf 109964249595932) (lf 13221568645) (lf 13221568645)) (node (lf 499749) (lf 900819985864507420) (lf 499749) (lf 499749)) (node (lf 7583965261) (lf 6125057697579801018376) (lf 7583965261) (lf 7583965261)) (lf 141303419347177)) (node (node (lf 25840603766799) (lf 116561319788628) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538661720085) (lf 7822239229252087496734) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901657) (lf 801722101290909716) (lf 8120901657) (lf 8120901657)) (lf 1153058410315284696)) (node (node (lf 3691192343) (lf 9372026932528314974224) (lf 3691192343) (lf 3691192343)) (node (lf 1126004373065121946) (lf 900818889842688052) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8929278100447367282850) (lf 8560172045895129923620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079)) (node (node (lf 125906229469349) (lf 900803496679899160) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893165191) (lf 1099000915631702052) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 936846584397103154) (lf 15906726059) (lf 15906726059)) (lf 3342703))) (node (node (node (lf 13355835527) (lf 878300893987373086) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810447) (lf 1080976068271767580) (lf 61026049810447) (lf 61026049810447)) (node (lf 1080978823360118928) (lf 1098953083654176776) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 68727329415253)) (node (node (lf 96217938911371) (lf 7526956208386795044880) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319574676) (lf 7822347315643144585246) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810635) (lf 9445831925420820168724) (lf 1810635) (lf 1810635)) (lf 114852675792889672121417788)) (node (node (lf 31337759285257) (lf 1143997876691763224) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 9372062982216054931510) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 1044926379994841126) (lf 16443547845) (lf 16443547845)) (lf 3309873)) (node (node (lf 100616656707719) (lf 9371900836136794882072) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668971721) (lf 950373881993625642) (lf 128107668971721) (lf 128107668971721)) (node (lf 131957302051020) (lf 1062957271447273528) (lf 131957302051020) (lf 131957302051020)) (lf 3441021))) (node (node (node (lf 84122371432581) (lf 819747502097350696) (lf 84122371432581) (lf 84122371432581)) (node (lf 385065) (lf 1144050653250650140) (lf 385065) (lf 385065)) (node (lf 134704470204565) (lf 8707628892800135020558) (lf 134704470204565) (lf 134704470204565)) (lf 1117027414004367540)) (node (node (lf 663569) (lf 1080943082922541072) (lf 663569) (lf 663569)) (node (lf 9076653868811560468630) (lf 7600842277067709333544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1024093) (lf 7674611236765148987428) (lf 1024093) (lf 1024093)) (lf 70927023841393)) (node (node (lf 4093878293) (lf 7379454317788934766616) (lf 4093878293) (lf 4093878293)) (node (lf 140200551833759) (lf 1144046255204171888) (lf 140200551833759) (lf 140200551833759)) (node (lf 1908841) (lf 1062942977796014122) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 2751782921) (lf 1116979577059786780) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162629) (lf 1153044112099770418) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735727) (lf 8781587032269226901566) (lf 140203907735727) (lf 140203907735727)) (lf 819744752043212816))))) (node (node (node (node (node (lf 155655) (lf 878297595049787416) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 819747494782369820) (lf 7046766629) (lf 7046766629)) (node (lf 14027432133) (lf 134155384815672) (lf 14027432133) (lf 14027432133)) (node (lf 140203773452495) (lf 9445804930211334963268) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 110511187435657) (lf 1144006675268616232) (lf 110511187435657) (lf 110511187435657)) (node (lf 925737) (lf 7379454321087469649950) (lf 925737) (lf 925737)) (node (lf 9003002017000365523092) (lf 8781496933888400261134) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523817079)) (node (node (lf 3422724115) (lf 6420178585559972954128) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 810740300225347624) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241755165) (lf 801730897383931940) (lf 6241755165) (lf 6241755165)) (lf 8658067577)) (node (node (lf 10551816850382935736334) (lf 6641611576436974796824) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17181425852) (lf 950362884595482632) (lf 17181425852) (lf 17181425852)) (node (lf 108807751488355205487820840) (lf 8560136020396645777450) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391821))) (node (node (node (lf 7158066364012550996100) (lf 1144021517937393688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 95665833492508) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 1071972723750453328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584194665)) (node (node (lf 11476787339) (lf 1144014371850010678) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834789) (lf 9371729702649489375262) (lf 33538661834789) (lf 33538661834789)) (node (lf 1630359) (lf 9445471637450629873684) (lf 1630359) (lf 1630359)) (lf 113643749955258445950943320)) (node (node (lf 99516071190661) (lf 7527082309176361648144) (lf 99516071190661) (lf 99516071190661)) (node (lf 16845873331) (lf 7600959373956556062766) (lf 16845873331) (lf 16845873331)) (node (lf 1876131) (lf 1153011673150717988) (lf 1876131) (lf 1876131)) (lf 3162383)) (node (node (lf 319523) (lf 9371756720948718764056) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 1004400584444756004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835670185) (lf 9445669807928862441514) (lf 136904835670185) (lf 136904835670185)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 131954482479132) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1116992771199516700) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 8560027915313891016712) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1153054011731837136)) (node (node (lf 81605370723237347941498886) (lf 1144046259834699888) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593222676) (lf 7600959365160463040542) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564270233) (lf 846758097833099284) (lf 14564270233) (lf 14564270233)) (lf 8523849851)) (node (node (lf 12282175639) (lf 756688302966538264) (lf 12282175639) (lf 12282175639)) (node (lf 68723570810909) (lf 8855392017465150701620) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 9002947946860493013028) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 8412526037914533249156) (lf 9150503878454858579992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 950362886608748582) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 9002857882564526833714) (lf 15772246187) (lf 15772246187)) (lf 3252619))) (node (node (node (lf 79790579942186610048679940) (lf 927848736225869854) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015105904783) (lf 1080977167783411740) (lf 105015105904783) (lf 105015105904783)) (node (lf 1990867) (lf 6272559595874242691086) (lf 1990867) (lf 1990867)) (lf 68727329169461)) (node (node (lf 6420178585566483398790) (lf 684626316519211024) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638441930791) (lf 9150539910550412492830) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826971) (lf 7674593222366639472676) (lf 1826971) (lf 1826971)) (lf 14093889002893577404478)) (node (node (lf 84122707067016) (lf 7379409281792660979736) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325175) (lf 9150666034429723279432) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 8707709970787567370278) (lf 7986864231) (lf 7986864231)) (lf 3424567)) (node (node (lf 127005875298439) (lf 9372062965723380514840) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262138234951729288) (lf 1071979318270083114) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574799) (lf 1099008059235991608) (lf 69826572574799) (lf 69826572574799)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 878301993096364056) (lf 1204357) (lf 1204357)) (node (lf 3825541129) (lf 954855485616750620) (lf 3825541129) (lf 3825541129)) (node (lf 15906480325) (lf 1004417078730031164) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762366017742) (lf 8781713142954398154832) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7379382255801213173892) (lf 918841538044854318) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92487031301390908245950482) (lf 8855193846986918133790) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104419557378146326) (lf 9003074035555431710734) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 17114800375)) (node (node (lf 7748434236364146507923) (lf 7526983229984559317008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 9371864816135868874792) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827023) (lf 8560090981101837107236) (lf 1827023) (lf 1827023)) (lf 17249067257)) (node (node (lf 999903581552459918) (lf 8855220865286147522584) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 1004396184921784334) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205353373736) (lf 9445579735936314867754) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457359))) (node (node (node (lf 4630585349) (lf 107213658325020) (lf 4630585349) (lf 4630585349)) (node (lf 15771984011) (lf 918833285130780700) (lf 15771984011) (lf 15771984011)) (node (lf 1712209) (lf 1099008066416705644) (lf 1712209) (lf 1712209)) (lf 8657969233)) (node (node (lf 13758505093) (lf 109964250021960) (lf 13758505093) (lf 13758505093)) (node (lf 64324987412501) (lf 7600869293167915466782) (lf 64324987412501) (lf 64324987412501)) (node (lf 729173) (lf 765693304271880212) (lf 729173) (lf 729173)) (lf 113643749955257345633878072)) (node (node (lf 810731505810817156) (lf 9371765723749927010320) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819259547) (lf 1116988373421981742) (lf 12819259547) (lf 12819259547)) (node (lf 1892515) (lf 9002857874867945439268) (lf 1892515) (lf 1892515)) (lf 3293461)) (node (node (lf 1368227) (lf 8855256894083166552088) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1004406082002976804) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 9003074050948594499626) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490145))) (node (node (node (lf 2617368583) (lf 13087244316) (lf 2617368583) (lf 2617368583)) (node (lf 4228243495) (lf 927851479636181020) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595529) (lf 8560036922513145774088) (lf 132505178595529) (lf 132505178595529)) (lf 16577896691)) (node (node (lf 113809185431691) (lf 684626310076760080) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322573461) (lf 900806795214782494) (lf 134702322573461) (lf 134702322573461)) (node (lf 761883) (lf 1153002877057695764) (lf 761883) (lf 761883)) (lf 2056435)) (node (node (lf 12282224791) (lf 900803493189877784) (lf 12282224791) (lf 12282224791)) (node (lf 34638307647519) (lf 1080962874937835572) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906709733) (lf 9445795905419894161444) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 88858040197222780681601030) (lf 8855364980474223640600) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147973) (lf 1098994318696153126) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389533805) (lf 936852081955274808) (lf 8389533805) (lf 8389533805)) (lf 3449251))) (node (node (node (lf 79791760605869320014209028) (lf 1080971123556745246) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 131403384938639) (lf 1117009263874179100) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 738668407972724750) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706483601589)) (node (node (lf 7600842271574514024582) (lf 783705503086903312) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015642841255) (lf 1080950780309930014) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056395) (lf 9002758795676143108132) (lf 2056395) (lf 2056395)) (lf 141304358887615)) (node (node (lf 118757524684936) (lf 8855148807692109463576) (lf 118757524684936) (lf 118757524684936)) (node (lf 12819292335) (lf 1080980467123880020) (lf 12819292335) (lf 12819292335)) (node (lf 15638257863) (lf 8707664936990316838954) (lf 15638257863) (lf 15638257863)) (lf 3227961)) (node (node (lf 8486322021408760414342) (lf 810734797835190300) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893214411) (lf 1153044111562899498) (lf 13893214411) (lf 13893214411)) (node (lf 110620845065368920025317422) (lf 8560226102284798001212) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 954852741401444376) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 1144006672784883740) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806735) (lf 1062972120223285308) (lf 61028331806735) (lf 61028331806735)) (node (lf 9372026984762097385646) (lf 9003074085033454960744) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7379454317793767399556) (lf 1144021519413788718) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12282388627) (lf 6641611579735509680158) (lf 12282388627) (lf 12282388627)) (node (lf 2023641) (lf 738671706507608084) (lf 2023641) (lf 2023641)) (lf 16577880247)) (node (node (lf 46730922074117) (lf 9150296708473952649232) (lf 46730922074117) (lf 46730922074117)) (node (lf 11511308765289750265880) (lf 1080956277868068904) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1585337443753328720) (lf 846766893926121508) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3195139)) (node (node (lf 2080612369) (lf 6715425574329711493144) (lf 2080612369) (lf 2080612369)) (node (lf 46734412161093) (lf 950352989795991572) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608430249) (lf 8707718980185845383210) (lf 128108608430249) (lf 128108608430249)) (lf 3391829))) (node (node (node (lf 1122437) (lf 107214463729692) (lf 1122437) (lf 1122437)) (node (lf 892971) (lf 1116991671687872540) (lf 892971) (lf 892971)) (node (lf 7583965263) (lf 6272559592575707807752) (lf 7583965263) (lf 7583965263)) (lf 141303419363561)) (node (node (lf 13691338884) (lf 1144026468625399884) (lf 13691338884) (lf 13691338884)) (node (lf 31339638464533) (lf 810734802667208734) (lf 31339638464533) (lf 31339638464533)) (node (lf 991321) (lf 8560054943508725055508) (lf 991321) (lf 991321)) (lf 136905641238745)) (node (node (lf 954862087049461892) (lf 8855355968876922372112) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855787295240175770) (lf 819754096549871668) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990851) (lf 8781505953182282924068) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 3557105701) (lf 7600959361861928157208) (lf 3557105701) (lf 3557105701)) (node (lf 15503794375) (lf 1062965521542905892) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 9445831937515448074282) (lf 16040960235) (lf 16040960235)) (lf 3228009))) (node (node (node (lf 13355786375) (lf 783715955963707422) (lf 13355786375) (lf 13355786375)) (node (lf 7449600047) (lf 109959484866588) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 846751500763332616) (lf 132505178579089) (lf 132505178579089)) (lf 16846315699)) (node (node (lf 96217938927759) (lf 6641512492847125954576) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322458773) (lf 9150503881753393463326) (lf 134702322458773) (lf 134702322458773)) (node (lf 614427) (lf 9003074038853966594068) (lf 614427) (lf 614427)) (lf 114852675792889672658419804)) (node (node (lf 1677910037) (lf 1080947480969052184) (lf 1677910037) (lf 1677910037)) (node (lf 1432179319744348190) (lf 1144013269855338548) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 16443613413) (lf 801731996895559718) (lf 16443613413) (lf 16443613413)) (lf 3178801)) (node (node (lf 100617059377319) (lf 8855392002071987912728) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455598217) (lf 1004406082405629994) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057873101) (lf 1062953972912341048) (lf 132507057873101) (lf 132507057873101)) (lf 3375485))) (node (node (node (lf 92919001325703) (lf 107212987924510) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071952929991475342) (lf 131949717749788) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771093) (lf 6936723447322287325198) (lf 134704738771093) (lf 134704738771093)) (lf 134705544077493)) (node (node (lf 5435957263) (lf 918813493921284112) (lf 5435957263) (lf 5435957263)) (node (lf 1107989974220161174) (lf 1144001175227432990) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 6936741473815424745508) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054)) (node (node (lf 1302683) (lf 6420223625954293252120) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 1144030862041382996) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 882798990016839722) (lf 16577781927) (lf 16577781927)) (lf 3244351)) (node (node (lf 31338833174565) (lf 927828389891653660) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772246155) (lf 1062965522482430002) (lf 15772246155) (lf 15772246155)) (node (lf 132507192058063) (lf 8707908141265799938108) (lf 132507192058063) (lf 132507192058063)) (lf 711647910458277904)))) (node (node (node (node (lf 1335435) (lf 1116999920173121560) (lf 1335435) (lf 1335435)) (node (lf 92919873962120) (lf 927837185984806940) (lf 92919873962120) (lf 92919873962120)) (node (lf 12322920481182758518798) (lf 1062965523690389572) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856913489) (lf 9445831974898843418734) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269899) (lf 107214464319540) (lf 1269899) (lf 1269899)) (node (lf 33538930286643) (lf 7822203200455068467230) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728663) (lf 7674584206371291693076) (lf 1728663) (lf 1728663)) (lf 9372063017957968363702)) (node (node (lf 83418980840616371656237060) (lf 6715371526736136437776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819341467) (lf 1144006672785571880) (lf 12819341467) (lf 12819341467)) (node (lf 1892581) (lf 1044925280483213348) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 237593) (lf 7822230218754297856024) (lf 237593) (lf 237593)) (node (lf 117111747322053) (lf 1004393987374891044) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474212521) (lf 8560172049193664806954) (lf 128108474212521) (lf 128108474212521)) (lf 3359063))) (node (node (node (lf 1220741) (lf 112163272884252) (lf 1220741) (lf 1220741)) (node (lf 892965) (lf 918834384642424860) (lf 892965) (lf 892965)) (node (lf 5436448785) (lf 6272631650169745866760) (lf 5436448785) (lf 5436448785)) (lf 132507057856721)) (node (node (lf 43432789811215) (lf 1117024659922944112) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524299813) (lf 8855256897381701435422) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564368585) (lf 7674647256766074994708) (lf 14564368585) (lf 14564368585)) (lf 1121531563521933528)) (node (node (lf 3691241495) (lf 1116971880747565072) (lf 3691241495) (lf 3691241495)) (node (lf 1126003272882405530) (lf 918833288352202804) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1876069) (lf 8707745998485074772004) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 125906229436549) (lf 9371846792941266337816) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 1153044111160246308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 1062947375842525234) (lf 16846282987) (lf 16846282987)) (lf 3375473))) (node (node (node (lf 11208417415) (lf 819744752982736926) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 1117004865827602460) (lf 61026049777679) (lf 61026049777679)) (node (lf 1080978823360086160) (lf 1152996279987929096) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 68727597867093)) (node (node (lf 113810124955787) (lf 7600743184681767469072) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098981675319459988) (lf 9150512888952648220702) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056413) (lf 6272640672762163413028) (lf 2056413) (lf 2056413)) (lf 114852675792886373586534460)) (node (node (lf 3825410057) (lf 6198817661073102192664) (lf 3825410057) (lf 3825410057)) (node (lf 1564831) (lf 1144014369366966326) (lf 1564831) (lf 1564831)) (node (lf 16443547813) (lf 1062940778772758566) (lf 16443547813) (lf 16443547813)) (lf 3162419)) (node (node (lf 127005875314855) (lf 9150666008041444212760) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035209) (lf 1004417077522071594) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233612) (lf 1062963868517138488) (lf 130307833233612) (lf 130307833233612)) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 900827139132686376) (lf 92918464454789) (lf 92918464454789)) (node (lf 925743) (lf 139646433460252) (lf 925743) (lf 925743)) (node (lf 9003002018649834406084) (lf 9002776797980024717326) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9150688575524852891828)) (node (node (lf 9731956873) (lf 1116971880478375952) (lf 9731956873) (lf 9731956873)) (node (lf 31339772813353) (lf 8855220874082240544808) (lf 31339772813353) (lf 31339772813353)) (node (lf 761885) (lf 8560054952304818077732) (lf 761885) (lf 761885)) (lf 8658083965)) (node (node (lf 10478164998020038606868) (lf 8855193843688383250456) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248542909) (lf 1144050653250683000) (lf 17248542909) (lf 17248542909)) (node (lf 66528037642313) (lf 1098971775351849002) (lf 66528037642313) (lf 66528037642313)) (lf 3195205)) (node (node (lf 7046766631) (lf 86869740339228) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285802504266) (lf 116011093688376) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507191861423) (lf 9003074061943710777406) (lf 132507191861423) (lf 132507191861423)) (lf 89620398440472))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810737553325326360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 900812289282998300) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832771277) (lf 140752454680632) (lf 14832771277) (lf 14832771277)) (node (lf 140203773452463) (lf 8707908152260916215888) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 110512261177481) (lf 819750800632234030) (lf 110512261177481) (lf 110512261177481)) (node (lf 925713) (lf 7527028273677414498334) (lf 925713) (lf 925713)) (node (lf 729159) (lf 9002857862773317533710) (lf 729159) (lf 729159)) (lf 8121147447)) (node (node (lf 10134659219) (lf 6641539514444890226704) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 9371756729744811786280) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369885) (lf 6936777502612443775012) (lf 8389369885) (lf 8389369885)) (lf 8658067569)) (node (node (lf 87421577519247) (lf 6715398552731947221016) (lf 87421577519247) (lf 87421577519247)) (node (lf 2097342) (lf 1044957718224109576) (lf 2097342) (lf 2097342)) (node (lf 108807456308923179341512744) (lf 8707709972986590625834) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457357))) (node (node (node (lf 1089541) (lf 89620801110044) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 1144009971319816220) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297806) (lf 1071986467847127148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7584194641)) (node (node (lf 13624270987) (lf 918844288233209928) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299827) (lf 6715425577628246376478) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023575) (lf 747678905762365460) (lf 2023575) (lf 2023575)) (lf 113643749955258445950943288)) (node (node (lf 117108257235077) (lf 9150395787665754980368) (lf 117108257235077) (lf 117108257235077)) (node (lf 12684976283) (lf 9371873826633658515502) (lf 12684976283) (lf 12684976283)) (node (lf 1925351) (lf 7674692301558441803812) (lf 1925351) (lf 1925351)) (lf 3293455)) (node (node (lf 352291) (lf 7527091320773662916632) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 116009483042852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063176) (lf 8707908131370195288106) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 136350381572124) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 100063880069148) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 8707601867903835865096) (lf 114912858317001) (lf 114912858317001)) (lf 1153054011731804368)) (node (node (lf 81605370723245044590043146) (lf 136352529088632) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 103915996995749) (lf 7822320294045380313118) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711884953) (lf 936830091722686484) (lf 16711884953) (lf 16711884953)) (lf 17114816755)) (node (node (lf 10671546515) (lf 783709901133414424) (lf 10671546515) (lf 10671546515)) (node (lf 8389107741) (lf 9150539922645040398388) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 8707908128071660404772) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 1026919682161262724) (lf 918817895189413912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 1044957720237375526) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 9003074055346641010738) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 954852741804097566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384971407) (lf 113258019799068) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728659) (lf 6936642382528994508814) (lf 1728659) (lf 1728659)) (lf 112434528969722038816768052)) (node (node (lf 7600842263877932630150) (lf 9371630615761105649680) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638307680295) (lf 954849990743326750) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728715) (lf 8560036937906308562980) (lf 1728715) (lf 1728715)) (lf 14093889002893308969022)) (node (node (lf 972861642219094152) (lf 7526983234382605828120) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819226783) (lf 1080973870054113352) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 8781505954281794551846) (lf 7449927719) (lf 7449927719)) (lf 3522871)) (node (node (lf 6715398561535624495238) (lf 1143997876692549656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8560262142083443769480) (lf 1098994318964588586) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826572574767) (lf 1153051255569743928) (lf 69826572574767) (lf 69826572574767)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 900827138058944536) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 1080956277062172700) (lf 7046897705) (lf 7046897705)) (node (lf 15906611405) (lf 1044951124644003900) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017710) (lf 9003074071839315427408) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7379454313395251101828) (lf 1080971124630487086) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12282405043) (lf 9150341752166807830558) (lf 12282405043) (lf 12282405043)) (node (lf 1777875) (lf 6125057704176870785044) (lf 1777875) (lf 1777875)) (lf 16712130791)) (node (node (lf 1220629) (lf 7600770206279531741200) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 8855364989270316662824) (lf 66524279021593) (lf 66524279021593)) (node (lf 2089183) (lf 8707664933691781955620) (lf 2089183) (lf 2089183)) (lf 17249067249)) (node (node (lf 999903581552427150) (lf 9150368770466037219352) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630403) (lf 1004417075643023374) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 7231979454286396899370) (lf 136905372803303) (lf 136905372803303)) (lf 3490127))) (node (node (node (lf 2483200005) (lf 95668450738204) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981793255562) (lf 927840484519739420) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523156041) (lf 1153052361456877678) (lf 44535523156041) (lf 44535523156041)) (lf 111225898279995991999184976)) (node (node (lf 9664807044) (lf 927853686511222860) (lf 9664807044) (lf 9664807044)) (node (lf 33538930286629) (lf 7822230222052832739358) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901717) (lf 6936741465019331723284) (lf 8120901717) (lf 8120901717)) (lf 136905775554793)) (node (node (lf 954846693886673028) (lf 7527172381168909221904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845889715) (lf 9372062977818008420398) (lf 16845889715) (lf 16845889715)) (node (lf 1990891) (lf 9445579732637779984420) (lf 1990891) (lf 1990891)) (lf 3326229)) (node (node (lf 1400995) (lf 9150404799263056248856) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 950367284521107492) (lf 5302198343) (lf 5302198343)) (node (lf 9150666052579047833768) (lf 9445795908718429044778) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 139651063988252) (lf 9597689991) (lf 9597689991)) (node (lf 3154436111) (lf 954873077803057180) (lf 3154436111) (lf 3154436111)) (node (lf 114912858284177) (lf 8707610875103090622472) (lf 114912858284177) (lf 114912858284177)) (lf 16846332147)) (node (node (lf 87420906365063) (lf 5829855753602429288464) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915996881045) (lf 9371846796239801221150) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007699) (lf 8707709960891962720276) (lf 1007699) (lf 1007699)) (lf 2056427)) (node (node (lf 12282159239) (lf 918817891967795224) (lf 12282159239) (lf 12282159239)) (node (lf 69823216672815) (lf 9372026952319524274228) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443580645) (lf 9445831934216913190948) (lf 16443580645) (lf 16443580645)) (lf 3309867)) (node (node (lf 88859811120685952419553314) (lf 9150512885654113337368) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035271) (lf 950357389318963242) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194637) (lf 1044938474622779448) (lf 7584194637) (lf 7584194637)) (lf 3506553))) (node (node (node (lf 84122371432583) (lf 1116982328389730334) (lf 84122371432583) (lf 84122371432583)) (node (lf 131404458745999) (lf 116556554731548) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762089264516544363790356) (lf 7010501416418004992014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641205973)) (node (node (lf 1187857) (lf 810727101253779472) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 9372026940224896368670) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 9445480653445977653284) (lf 1663131) (lf 1663131)) (lf 9445881521099734106334)) (node (node (lf 118757524668552) (lf 9150296712871999160344) (lf 118757524668552) (lf 118757524668552)) (node (lf 12819292319) (lf 9372026969911710318676) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 9002812842170206535722) (lf 15638257831) (lf 15638257831)) (lf 3277113)) (node (node (lf 8486322024707295297670) (lf 819741997224149020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 116010422566962) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735787) (lf 8707800054874742849596) (lf 140203907735787) (lf 140203907735787)) (lf 878285499884830736)))) (node (node (node (node (lf 1335431) (lf 954870333587488792) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 810743593928343580) (lf 128104447402149) (lf 128104447402149)) (node (lf 12322920481182758551622) (lf 1071972722408276028) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9372022478413690945710) (lf 9445795942803289505896) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1138699) (lf 819754099167117364) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 6715398556030482104350) (lf 16308953267) (lf 16308953267)) (node (lf 1777815) (lf 6936714443421567451156) (lf 1777815) (lf 1777815)) (lf 17114783975)) (node (node (lf 46732801155093) (lf 711647914283483152) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511308765289616048152) (lf 9372026945722454507560) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 843877) (lf 855774093315080228) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 253981) (lf 7379508360984463310872) (lf 253981) (lf 253981)) (node (lf 97926681079912863791333380) (lf 950362885400789012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803301) (lf 8781505956480817807402) (lf 136905372803301) (lf 136905372803301)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 100066497314844) (lf 10000343173) (lf 10000343173)) (node (lf 4093992997) (lf 98964368424988) (lf 4093992997) (lf 4093992997)) (node (lf 5436465169) (lf 6936642379230459625480) (lf 5436465169) (lf 5436465169)) (lf 132507192074449)) (node (node (lf 13691388036) (lf 1080980471888609364) (lf 13691388036) (lf 13691388036)) (node (lf 64325255864357) (lf 9371756724247253647390) (lf 64325255864357) (lf 64325255864357)) (node (lf 729113) (lf 8707628896098669903892) (lf 729113) (lf 729113)) (lf 141303956185305)) (node (node (lf 954862087250813060) (lf 9150539902853831098384) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126004373065187498) (lf 7527172400960118521908) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990819) (lf 9002866882067200196644) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 88255274414891845003001860) (lf 8855337958876459368472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512007) (lf 1062972118612672548) (lf 13490512007) (lf 13490512007)) (node (lf 16846266603) (lf 846774590507515954) (lf 16846266603) (lf 16846266603)) (lf 3342697))) (node (node (node (lf 10134610055) (lf 878297595452440606) (lf 10134610055) (lf 10134610055)) (node (lf 7449468943) (lf 1144024264971190300) (lf 7449468943) (lf 7449468943)) (node (lf 132505178546321) (lf 1044909887320424456) (lf 132505178546321) (lf 132505178546321)) (lf 9224480056519836713138)) (node (node (lf 113810124972175) (lf 6715299469142098378768) (lf 113810124972175) (lf 113810124972175)) (node (lf 846776247694688404) (lf 918821193724297246) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007643) (lf 9445795896623801139220) (lf 1007643) (lf 1007643)) (lf 114852675792889672658419772)) (node (node (lf 1677893641) (lf 1116976278524887064) (lf 1677893641) (lf 1677893641)) (node (lf 1432213954964602910) (lf 918834387863830582) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15906676933) (lf 846767993437749286) (lf 15906676933) (lf 15906676933)) (lf 3211569)) (node (node (lf 96218610196615) (lf 9150539907251877609496) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906181) (lf 950363986388828202) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823949) (lf 1071961172301299768) (lf 132507057823949) (lf 132507057823949)) (lf 3391869))) (node (node (node (lf 110511187370119) (lf 1144021518340046878) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664260750) (lf 1144046255204073500) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 6936741461720796839950) (lf 121510330671253) (lf 121510330671253)) (lf 1117027414004498644)) (node (node (lf 139273) (lf 927820693310242832) (lf 139273) (lf 139273)) (node (lf 1107986125593821334) (lf 6641611585233067819048) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761941) (lf 7010528450110397169700) (lf 761941) (lf 761941)) (lf 2105473)) (node (node (lf 1269907) (lf 6641584554839210524696) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 1117024657305698416) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 936842186350592042) (lf 15503777959) (lf 15503777959)) (lf 3309887)) (node (node (lf 22542605918217) (lf 954849988058529820) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 1098994319501459506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192058031) (lf 9003074060844199149628) (lf 132507192058031) (lf 132507192058031)) (lf 878288798419763216)))) (node (node (node (node (lf 1597579) (lf 89620399226904) (lf 1597579) (lf 1597579)) (node (lf 127554691580068) (lf 954858784151683100) (lf 127554691580068) (lf 127554691580068)) (node (lf 131405666967695) (lf 1153037516237963332) (lf 131405666967695) (lf 131405666967695)) (lf 7584211049)) (node (node (lf 1400971) (lf 918841538581725238) (lf 1400971) (lf 1400971)) (node (lf 31339638579237) (lf 8855220868584682405918) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023647) (lf 8560027921910960783380) (lf 2023647) (lf 2023647)) (lf 2039929)) (node (node (lf 99516071190675) (lf 7379454313390888255504) (lf 99516071190675) (lf 99516071190675)) (node (lf 16845889725) (lf 7527082325669036064814) (lf 16845889725) (lf 16845889725)) (node (lf 1925349) (lf 1062939679261130788) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 237585) (lf 8855247886883911794712) (lf 237585) (lf 237585)) (node (lf 117111478853765) (lf 950352990869733412) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803273) (lf 9445615764733333897258) (lf 136905372803273) (lf 136905372803273)) (lf 3424599))) (node (node (node (lf 1351813) (lf 113262784528412) (lf 1351813) (lf 1351813)) (node (lf 892989) (lf 927841584031383580) (lf 892989) (lf 892989)) (node (lf 7583965257) (lf 6567779555349635563528) (lf 7583965257) (lf 7583965257)) (lf 141303419347153)) (node (node (lf 43433863553039) (lf 1117024662070427760) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299797) (lf 9150404802561591132190) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711885013) (lf 8707664924895688933396) (lf 16711885013) (lf 16711885013)) (lf 1153058410315186392)) (node (node (lf 10268893331) (lf 9372062961325334003728) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372394033306) (lf 9371864822732938641460) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7047258181) (lf 9002893903664964468772) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 810740302977712260) (lf 7600977376260437671960) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1646665) (lf 950352991003951142) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1098976173398360114) (lf 16040943819) (lf 16040943819)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 878301993499017246) (lf 13356032135) (lf 13356032135)) (node (lf 105015105904807) (lf 112158508154908) (lf 105015105904807) (lf 105015105904807)) (node (lf 696403) (lf 8707709954294892953608) (lf 696403) (lf 696403)) (lf 68727597867061)) (node (node (lf 96217938911367) (lf 7822104113566684741648) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 927828392979054622) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 6567788577942053109796) (lf 1810587) (lf 1810587)) (lf 2089087)) (node (node (lf 84628054252196339615170568) (lf 6420178589958019465240) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 2089151) (lf 7600977402648716738632) (lf 2089151) (lf 2089151)) (node (lf 15369543845) (lf 1098969576328593446) (lf 15369543845) (lf 15369543845)) (lf 3424565)) (node (node (lf 100617059360903) (lf 1080947481775046680) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262142083443769540) (lf 1044951123436044330) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957302001868) (lf 1062977062656868408) (lf 131957302001868) (lf 131957302001868)) (lf 3539325))) (node (node (node (lf 110510650499205) (lf 1080971124227833896) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583686697) (lf 6420223629252828135454) (lf 7583686697) (lf 7583686697)) (node (lf 8117540287063797563540) (lf 1062927584633225230) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1103514964915290292)) (node (node (lf 14026940559) (lf 79173158928400) (lf 14026940559) (lf 14026940559)) (node (lf 31339772813337) (lf 783718702461075496) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369941) (lf 8707628904894762926116) (lf 8389369941) (lf 8389369941)) (lf 8658083961)) (node (node (lf 1302559) (lf 9150341748868272947224) (lf 1302559) (lf 1302559)) (node (lf 1556668) (lf 1004392885984198664) (lf 1556668) (lf 1556668)) (node (lf 66528037642281) (lf 1153014971685601322) (lf 66528037642281) (lf 66528037642281)) (lf 3260741)) (node (node (lf 31338833174537) (lf 1144001175226662940) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027432139) (lf 127558314950712) (lf 14027432139) (lf 14027432139)) (node (lf 140203773485263) (lf 9445795919713545322558) (lf 140203773485263) (lf 140203773485263)) (lf 107212584484888))))) (node (node (node (node (node (lf 1106053) (lf 878300893584719896) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 918826688060915740) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906513101) (lf 950367286131720252) (lf 15906513101) (lf 15906513101)) (node (lf 131407143362735) (lf 8781695128555888640080) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 110512261243017) (lf 878301994572759086) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369155862459121680) (lf 7600815249972386922526) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 974937) (lf 8707800029585975410702) (lf 974937) (lf 974937)) (lf 8523800631)) (node (node (lf 10403094675) (lf 6715326490739862650896) (lf 10403094675) (lf 10403094675)) (node (lf 31339638497305) (lf 9371765736944066543656) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832804045) (lf 7231925407792333471780) (lf 14832804045) (lf 14832804045)) (lf 8658034801)) (node (node (lf 999886538786652302) (lf 7600842268271616311320) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2097340) (lf 1062965519663857672) (lf 2097340) (lf 2097340)) (node (lf 108807751456828358694338600) (lf 8781496949281563050026) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490125))) (node (node (node (lf 1409359877) (lf 107212987154460) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 819754091852234780) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125265038) (lf 1071986468652433516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8657969257)) (node (node (lf 13624500363) (lf 927851487487967304) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 7379508364282998194206) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 9002758786880050085908) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 113643749955258445950812216)) (node (node (lf 117110136316053) (lf 810727106085814288) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845873323) (lf 1080959576402952238) (lf 16845873323) (lf 16845873323)) (node (lf 1990887) (lf 8560136017098110894116) (lf 1990887) (lf 1990887)) (lf 3195157)) (node (node (lf 417827) (lf 7600878297068635340824) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 122606552809508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579048063144) (lf 9003056036550084984874) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440993))) (node (node (node (lf 1006706695) (lf 136352529055772) (lf 1006706695) (lf 1006706695)) (node (lf 3154468879) (lf 1144014369366392860) (lf 3154468879) (lf 3154468879)) (node (lf 132505178595533) (lf 9445471630853560107016) (lf 132505178595533) (lf 132505178595533)) (lf 1153054011597586640)) (node (node (lf 87420906365067) (lf 1144050657881211000) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517816152213) (lf 8855337962174994251806) (lf 99517816152213) (lf 99517816152213)) (node (lf 761931) (lf 1062930883168108564) (lf 761931) (lf 761931)) (lf 17114816747)) (node (node (lf 12282159251) (lf 810731499300290584) (lf 12282159251) (lf 12282159251)) (node (lf 1548469) (lf 954862085371232308) (lf 1548469) (lf 1548469)) (node (lf 7852564517) (lf 9003056033251550101540) (lf 7852564517) (lf 7852564517)) (lf 3211559)) (node (node (lf 1368103) (lf 9371864807339775852568) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1062940778772979750) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 9445795913116475555890) (lf 1941613) (lf 1941613)) (lf 3408249))) (node (node (node (lf 79791760605869319544422404) (lf 954870333990141982) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015105872015) (lf 1144027563506122780) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 6125057700878335901710) (lf 1744981) (lf 1744981)) (lf 136905641320661)) (node (node (lf 7600842271574581174410) (lf 711647907975233552) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 93696104730989123407855638) (lf 9371900839435329765406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 8707610890496253411364) (lf 2056403) (lf 2056403)) (lf 141304358985919)) (node (node (lf 118757524684948) (lf 7600770210677578252312) (lf 118757524684948) (lf 118757524684948)) (node (lf 17114325167) (lf 8855365009061525962828) (lf 17114325167) (lf 17114325167)) (node (lf 16040927463) (lf 8707908129171172032550) (lf 16040927463) (lf 16040927463)) (lf 3178809)) (node (node (lf 8486322024707362447522) (lf 756691601501437980) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8560262142083443753096) (lf 1099000916034355242) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856700463) (lf 1153055653616320568) (lf 62129856700463) (lf 62129856700463)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 918841536568459288) (lf 1597573) (lf 1597573)) (node (lf 7046766601) (lf 1116985074618007580) (lf 7046766601) (lf 7046766601)) (node (lf 8707854109071898132676) (lf 1044957721713770556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855513644349823500462) (lf 9445795929609149972560) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7379454317793297612932) (lf 95668451377198) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12148170899) (lf 756691607138664478) (lf 12148170899) (lf 12148170899)) (node (lf 1827033) (lf 6272631656766815633428) (lf 1827033) (lf 1827033)) (lf 16712130743)) (node (node (lf 29139004497941) (lf 7822131135164449013776) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511025036863824265240) (lf 9371873823335123632168) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826975) (lf 9002812838871671652388) (lf 1826975) (lf 1826975)) (lf 17249018097)) (node (node (lf 8191210140077751713934) (lf 783709906368053272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 1071979316391034894) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 7674701312056231444522) (lf 136904835915977) (lf 136904835915977)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 107214061027356) (lf 4630683653) (lf 4630683653)) (node (lf 352293) (lf 954862082686615580) (lf 352293) (lf 352293)) (node (lf 5436465229) (lf 1153055659186454644) (lf 5436465229) (lf 5436465229)) (lf 132507192107241)) (node (node (lf 112159850840196) (lf 1080976073842098252) (lf 112159850840196) (lf 112159850840196)) (node (lf 33538930286613) (lf 8855247890182446678046) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973385241) (lf 7231889370199221420052) (lf 5973385241) (lf 5973385241)) (lf 141303956300009)) (node (node (lf 954862087250813074) (lf 8855337954478412857360) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819194011) (lf 1144009971320455214) (lf 12819194011) (lf 12819194011)) (node (lf 1925315) (lf 7674701308757696561188) (lf 1925315) (lf 1925315)) (lf 3424537)) (node (node (lf 1466531) (lf 819738703387082776) (lf 1466531) (lf 1466531)) (node (lf 4899528711) (lf 1004417077119418404) (lf 4899528711) (lf 4899528711)) (node (lf 9150666052578913616040) (lf 9003083058147849257002) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162467))) (node (node (node (lf 10134560903) (lf 756694358199435294) (lf 10134560903) (lf 10134560903)) (node (lf 7449468967) (lf 1080973869248479260) (lf 7449468967) (lf 7449468967)) (node (lf 132505178595473) (lf 9445480638052814864392) (lf 132505178595473) (lf 132505178595473)) (lf 16443662515)) (node (node (lf 96216999387271) (lf 6198790635077291409424) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859460773) (lf 7822338308443889827870) (lf 134702859460773) (lf 134702859460773)) (node (lf 679963) (lf 9002857866071852417044) (lf 679963) (lf 679963)) (lf 70926889558077)) (node (node (lf 6715326495144419672198) (lf 927825091356753944) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216672799) (lf 1116991671956865076) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638241477) (lf 6936741474914936373286) (lf 15638241477) (lf 15638241477)) (lf 3391789)) (node (node (lf 88859811084653856798556166) (lf 927825094444171288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 116009885696042) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501029) (lf 1062952873400696888) (lf 8389501029) (lf 8389501029)) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 1116999920575774750) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780147877691534) (lf 1144030862041055260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 8707601871202370748430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641205941)) (node (node (lf 1140973577) (lf 819734300642738192) (lf 1140973577) (lf 1140973577)) (node (lf 855784546461073558) (lf 1116979577328959518) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056347) (lf 6567806592340562624548) (lf 2056347) (lf 2056347)) (lf 9445881521099733975230)) (node (node (lf 10671579283) (lf 711652312329994264) (lf 10671579283) (lf 10671579283)) (node (lf 17114325175) (lf 1117009264142909524) (lf 17114325175) (lf 17114325175)) (node (lf 16040911047) (lf 9445534699940041080874) (lf 16040911047) (lf 16040911047)) (lf 3309881)) (node (node (lf 1384489) (lf 900806791724777500) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 122607492333618) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090799) (lf 8781587031169715273788) (lf 132507192090799) (lf 132507192090799)) (lf 79169333723152)))) (node (node (node (node (lf 1597575) (lf 1080953530968047640) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 900815587817930780) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322785372643846045710) (lf 1098994320172548156) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1974385) (lf 9445804952201567518828) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 954870335466537012) (lf 2885804043) (lf 2885804043)) (node (lf 8929043885775664726162) (lf 7379481342685233922078) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728711) (lf 7010501419716539875348) (lf 1728711) (lf 1728711)) (lf 17114783927)) (node (node (lf 46732801187861) (lf 9371657637358869921808) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819341491) (lf 1116985074887098408) (lf 12819341491) (lf 12819341491)) (node (lf 942183) (lf 882795691481956388) (lf 942183) (lf 942183)) (lf 3514795)) (node (node (lf 253977) (lf 7527082313574408159256) (lf 253977) (lf 253977)) (node (lf 97926681115941660810297348) (lf 1062965520469164052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388457) (lf 9002866885365735079978) (lf 132506789388457) (lf 132506789388457)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 107214597963804) (lf 11074084997) (lf 11074084997)) (node (lf 7315365931) (lf 1144013269854748700) (lf 7315365931) (lf 7315365931)) (node (lf 5436448841) (lf 8707529810309797806088) (lf 5436448841) (lf 5436448841)) (lf 141303419363537)) (node (node (lf 1171471) (lf 1117009268907638868) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 7379517371482252951582) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901705) (lf 9002776801278559600660) (lf 8120901705) (lf 8120901705)) (lf 1153058410315284712)) (node (node (lf 1237015) (lf 1080943083728535568) (lf 1237015) (lf 1237015)) (node (lf 1126004373065187482) (lf 9150485879449511854132) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1597603) (lf 7674728330355460833316) (lf 1597603) (lf 1597603)) (lf 3440927)) (node (node (lf 99517145063557) (lf 9150485864056349065240) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503843527) (lf 1098994318561935396) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 855781789896474674) (lf 15906726091) (lf 15906726091)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 810737553727979550) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 954875276826345500) (lf 61026049810471) (lf 61026049810471)) (node (lf 1080978823360118984) (lf 1062924286098341896) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2007157)) (node (node (lf 113811198713999) (lf 7379382255796850196496) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098981675319574692) (lf 9371864810638310735902) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827037) (lf 9445804903823055896596) (lf 1827037) (lf 1827037)) (lf 114852675792889672658288700)) (node (node (lf 3825410069) (lf 83571205439512) (lf 3825410069) (lf 3825410069)) (node (lf 1564855) (lf 1116992771468492854) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 936839987327336486) (lf 15906676901) (lf 15906676901)) (lf 3244337)) (node (node (lf 127005338443943) (lf 954846692208443416) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595131529) (lf 950367284923760682) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957302051044) (lf 1098982770468175928) (lf 131957302051044) (lf 131957302051044)) (lf 3416479))) (node (node (node (lf 110512261111943) (lf 810740302842593320) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176664227982) (lf 136347764326428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206549) (lf 7231889366900686536718) (lf 134705007206549) (lf 134705007206549)) (lf 1117027414004498612)) (node (node (lf 5435957257) (lf 954842291477118992) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220062870) (lf 6715398561528040243240) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761933) (lf 7231889378995314442276) (lf 761933) (lf 761933)) (lf 70927023841401)) (node (node (lf 1269899) (lf 6715371531134182948888) (lf 1269899) (lf 1269899)) (node (lf 140200551833775) (lf 9372063014101892137072) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870068535266164902) (lf 1044928579018096682) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935)) (node (node (lf 3825541159) (lf 1080950779503951900) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 1099000916571226162) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 9445795918614033694780) (lf 140203907735759) (lf 140203907735759)) (lf 878297594512916496)))) (node (node (node (node (lf 1335443) (lf 107212585271320) (lf 1335443) (lf 1335443)) (node (lf 127554691580040) (lf 1080959575597105180) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405532717199) (lf 1062965524495695952) (lf 131405532717199) (lf 131405532717199)) (lf 7584211025)) (node (node (lf 1663115) (lf 1116992774085738550) (lf 1663115) (lf 1663115)) (node (lf 31339638579221) (lf 9150368773764572102686) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826967) (lf 8707601874500905631764) (lf 1826967) (lf 1826967)) (lf 70926621122617)) (node (node (lf 117108257235091) (lf 6715398548333900709904) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685041835) (lf 9150395804158429397038) (lf 12685041835) (lf 12685041835)) (node (lf 1990885) (lf 1071946878650089508) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 204817) (lf 9150395792063801491480) (lf 204817) (lf 204817)) (node (lf 125908377247941) (lf 1004396186398179364) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803241) (lf 8707800044979138199594) (lf 136905372803241) (lf 136905372803241)) (lf 3490135))) (node (node (node (lf 1613957) (lf 116559171977244) (lf 1613957) (lf 1613957)) (node (lf 1351139265865924644) (lf 954863182198259740) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 5436416017) (lf 738665109437841416) (lf 5436416017) (lf 5436416017)) (lf 141303419314385)) (node (node (lf 43433863667727) (lf 131954482577520) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 819742001921966110) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368537) (lf 9002812830075578630164) (lf 14564368537) (lf 14564368537)) (lf 1153058410180968664)) (node (node (lf 10671562903) (lf 1143993478646038544) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 8855364995867386429492) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 9445615761434799013924) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 1026919682362613922) (lf 7822338305145354944536) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 44535120453701) (lf 1004396186532397094) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 1153019369732112434) (lf 16040943787) (lf 16040943787)) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 900827138461597726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 1144026463994478620) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745107) (lf 9002893888271801679880) (lf 1745107) (lf 1745107)) (lf 66528305913909)) (node (node (lf 113810124955783) (lf 8855121781696298680336) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638441930803) (lf 9371873817837565493278) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827019) (lf 747687701855387684) (lf 1827019) (lf 1827019)) (lf 14093889002893577470062)) (node (node (lf 84122774184073) (lf 6641539518842936737816) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292335) (lf 8855355999663247949896) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 1153012772662345766) (lf 7449944167) (lf 7449944167)) (lf 3522869)) (node (node (lf 127005875364007) (lf 9372026936926361485336) (lf 127005875364007) (lf 127005875364007)) (node (lf 7969930299079227113608) (lf 1062965521945559082) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 1099005860212703288) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 1116985077504344104) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583686673) (lf 6641584558137745408030) (lf 7583686673) (lf 7583686673)) (node (lf 9003002018649834406036) (lf 7231970431693979353102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1117027413064843444)) (node (node (lf 14026940553) (lf 1143993478645252112) (lf 14026940553) (lf 14026940553)) (node (lf 66524279136309) (lf 9371729708147047514152) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241820701) (lf 9002776810074652622884) (lf 6241820701) (lf 6241820701)) (lf 8658083953)) (node (node (lf 2080563215) (lf 756688308603781144) (lf 2080563215) (lf 2080563215)) (node (lf 17181425852) (lf 950352988990685192) (lf 17181425852) (lf 17181425852)) (node (lf 66527500509225) (lf 7231970447087142141994) (lf 66527500509225) (lf 66527500509225)) (lf 3293509)) (node (node (lf 3825541157) (lf 783718697226534940) (lf 3825541157) (lf 3825541157)) (node (lf 13758980293) (lf 129756532932664) (lf 13758980293) (lf 13758980293)) (node (lf 140203773485231) (lf 9003083069142965534782) (lf 140203773485231) (lf 140203773485231)) (lf 734173610880778264))))))
set_option maxRecDepth 524288 in
private def p25439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f622f847c8903117c24043f5871e0fd21d1c38b07450e961c583a48847142c21143bb871a0eea116c1ad0459109628584248843142c21044278a16109a214c50b08511bce28686f28ddb143437646f18a1a1bc214bc1af052d38760d78e1c9e93050c717418d8a1e06320c3c50f030d062628781888ddf14343774e2d8a1e38b27a3c13d02c9063e287818e9e8b378c2348dd89e870ec422683e49e83034c0b983710317143c0c54f3f8f8a1a9a79ec03301113cee22883de9e7313e436186831de90ba609c82e89e6f12940b34f35856e0afc6894f3382ce05ac08f8efc82e3143c0b84f31879e129a757c6631d5d1e1e3ed87ad0f0d3abe22e850506863aba797c7970fb53cb60a181689d5f1b5c08b8eae819b031c06680229e57128c1f24ef589661c0c77a4f298d061bdc36185050686197477acf0d0dad1f563e386a28f271a0c37b86c3095a196c35387c70fae1e4c3ea8ef49dc706a477147e18892103a39ac7790e691f7e3f087df0dc13c9e34786bc9e4b0c0c791c6850d513c86055802288db11742364f1f8d7a15ac2534f1d8d161ae278dc45502013a4e2868e929e33130c0418101013202cc01f803b07be128c0b247978f5a1e5a3c4c7e10f113c5e01980ac9d8306b47604f15869a3c3a3ddcebb0f753c4e22e84ad022e197c27f846e88f7117c23d457588be15d23dec7bf0f793c4624a84a50d713a6e2878e9a9c53143c7144f0f83920ba223fc45f08fd3c3635382f185e21f52785ceff0d4d0486094812100453c261f584f085e31f5c3e342ef85de12941784f0782863c1625f81669e07117432d846e9d270dbc74940e7883a039a780c0831c6d3bfe2c587c69dfb01e403680229df7197c353436d8a1e0db2732c6c31d6d1d8673287608f8b3aec3e2479b8fc21e6c2454ef98d221a5429c478b8f7e1e2a77bc65d0d4d3bd6282845d0cb61b5c0bc846e9de704fc76f4ef18a1e0dd4714447f824e11fa777c57b0d513b1e1a88ec69ddb12c421e85129dd7118c2784ee99c46008a773c44f084d3b9634786b89dc715440df4edf8a1e3b7a74bc50f06c23b1474b816f00453b8624e84a51dbf0d6c7144edd81ae38ca3b1c7cb0ec51cbe3e5872e9db71a3434485388d8f14341b486ef09de0622362c6c70d8a14e276cc03b02563b5e00c80b28e57117c3954ed58a1a1b241ba86f29da7117c283847e9da3117c23f447b873611ea3d5c54b0bad1afe22f847a81271eb43d540918122001c049466f8ace152c35f45ff8bfe181429c46698cd219bc29c4ecf851a0cca766c28d066d3b2e2f685f10a713b2626281669d8f17943714ec58a1e0d840a581889d4b1314752417182e2031c0c347658ef21d92761c4c10b3a1af2754cea90f253b062dc822c9d7f3adc75ec7a31d771f843ef4eb9851a0bca75bc687069e1b8217cc1df05f13ad62ce86449d671e3436b4eb18fae1f52757c7d91d5a11ba3cac7950dae1f2c3ec4ead8f961e521b6c36d029638a2755c7d51d531f5c3f14ea78d921a2c286870b06ba1bba3c6c78d0fa93a960a181669d47117c33685bd0a711ce63d687388e631f5c3984ea18f561eb43e64e9f82861a5c1794e9d8d861b5a74dc13f1c513a6625e86b89d2f05c40c445758a0e0e6c23e45738aea15cc2534e958b7e1832749c6c90d2e1bba748c03b01653a3e04e80ac9d1b00ec71180ac9d17156423c867e9d13152c2d34e858ada3a1205ac5530bb502c6058800901693a1e26084a69c6315c42df8e3103d93a1602b81ec9d07156433b4e8181c601542534e7f833a250a73ec19b11d139ee3478e798982168c35d4e7789e2388c1ff80b28eff1e843bf4e75880210342784e7393d639c60cb89469cdf0424736c03b0255102620484f09cd70ed40114397871211a41cb4e698976129a3d9c04308f204ca35fc62f0b511ade35b84930d7d1d5e3ab87c30f65399e0bb8175004539963f087c49cc7097c02b822d0a4a07b2389c1951209001638980049cc3155c2eb4e519ca20a1a1d4c38b08160ea21ccc3890a8a11a41cc4e5f8352010416681c48eb71f3c3ad4e5d8d6a1abc2534e5b87160ea272cc05d094d395e2b385a68f831df43db87c09cab06a401e81bc9ca7015c0f447458f9e1d122dbc5b50b6e13c2728c7450f9e1d4a0f1c5390046078c29c80230d32393e0a682f69c9b06a42ad864f038a002c14b4e4b8d6219da724c1a90ab600f40e24e47871601142ae83a49c8b0e2c022855d074d1cae25e84808e2b1c543954e31802208b249ac49505ed1cde0d480450aba07022eec03d015917662ec851d0bb903a624587370f961e72073c0e7002203a22d7c925126a198c49d45ad8b5e146c2d643d58a1638c21e5c3d50796129a721c5bf0c1d39062e0822c9c7f16f43054e3d867638ee36686cb0a710f9e0b8802287c30f9c24883e08b7b16f42dd84f09c73130c0b44e37898605aa71ac7a50b171f5c3c945898b1614542c4478d8fae1e9238bc7170f1938ce28583b107d611142114e318762109a309c6c90de1184630985250c2138be262816a8f1f170c278416d864e13c20b1c16d092a058a19ac77b0fa21e3a199c33509de0cca716c14502de063a715c54d0b4938a60b981889c4f1284249808707c5389625c83050d4d388e04d809f09e13886018802b1889387e298851d0082071270ec109052d) (q (ReplayFast.packedGroup 6 0x2702844c8df08722362843c19d128d4216021802296a32d3c37d8b50a10713dc289508186d2033206fc4f70872144a06dc0df01b6008a83fc65708f541f60208482a0f72ac43428aa4a0f30104022847ca0ef14a4297860ea0eb159c2d2851d0c1d41ce0cd8832a0e307b434a85710de52cee27c84f7167541be2e585cd167541b62688414a0d7193c834c5530ced418e35f90631da1419e33b855908f9419676886bf0212418e021812a8f8b11542d083e48d4f1bdc36186a70f8a1b7a830c57303d9417e2518149084641761f880228aeb12ec2ba505b807600fc23e40cda072033282cc1d504dd03360669057a07206340c5814907cd38062f48e00a0ab03240678022a0a701ec0378022a0a300f4805504f81320392826c6c906ba1c34377504b832a251a824c4eb081d411e1ad8173066d41160b9818aa087125425183e281a30ee40688422a08308ec67a503f955210bc555503d8a9a191a81dc1991195407e042901ea07305bc0a28188a06f1bec4f15035854a0b9a301c603072940ce0a28edea0631a9c17886daa05f0fa420c502d8ca60a5a7adc1491eb540ae069818aa0531a143418a46a04f0d94069818ca04b0da4377502381c2062a810c5d10db1407e2d0845507c14076342868316b5406e117823b0472361280cc041202f156c0e2501581ae0402809c68713593af637283d99d7a144a1e6c3d9079a129a808c56b0ad2129a807c4f508d5403625a89d4826b04d4289500b8aae0712797cf2f1d39402632f89269e7f19743618f3f0dc1401e0498512a00b1a9c801cea10a254006341868513613ffe19b8e4106651fae004822c8ecb1d943f54ffd895a196c27e8f0a9ff7197c32e89d69ff3021c0a18e368fbf17e437841358fbe1e8a097c135001604ba7fbc65b0d4d3fd6260859d07b93fce2b681ec9fe30a54146867c9fdf028c011428b81460a2a7f6c6c31d5d3f6e1ab83471fb53fae2df826104593fa62dc8e609fb71a3c7ed828d0d760bbc16c82d70082154410a81c09fcf02741164fe5888e10927f1c55b0ce93f861ae85f90c253b0e3878ec29fbf17dc2104fdd894a063a727c1d31c9e0bbc14980229fb7125424983571d713f6601e81c49faf1a0c3534fd583a608727e9c5930b3614e27e8c5530b6614e278ec70b1e393f3e14686c9066d3f362df85389f9708a419c46038f021d0a2fec6030bfa14e27e4c55507493f1e1dd84a69dff3bfc3514fc582763994343848b0fc93f0e29386769f83193433b4fbf828202327dec09901593eee17f86a69f731b243794fb7876210827dac14302d53ece0b887b69f6313441fd4faf810e058a7d6c6890ca93eae01f83a29f53131479b8fa09f4f00fc7d2c559074d3e8e1d68ec69f4313142cf86bc9ebb13d4255843707263d727cfc10101523e76068802281bb167c35b40d981b203740114f9b8afe3c927ccc08102c53e5e34586ec9f2b02040b54f93852a19527abc6871ead3e462cc85389f1f157472d4f8d894a05aa7c5c78b0f510de61bc81889e173c2c2354f898bbe1b7a7c3c03f07493e1627e81150cc611aa7bdc7010d861a0c7bd4f8386ea3dfa7c0c01302553dfe36486ee9efb1b0c36f4f7b8bc61b7a7bcc03b01593dde26886de9eeb089c19c4f678d061b0c245879f0fca1f643e68f669ee71b0c34186de9ee3006409547178a4e19d220fc7170fb5022e008808a87eb16f420f83f49e470c147914f6f8762108a7b6c5530bad3dae1f684f09ed3026405947bf829a1efa7b3c6df0d461b4c2ef85790b8e19027b2ce3503693d8e04284c10b463d0a7b0c15518ad3d3e27a865f1e9d3d767ae846c9ebf12540b84f5d8b161e942894f5b828a008a7acc6831eaf1b0c3704f5582e6061a74bce9707c53d4e2ac83a48cff0fac21046798cfe147c33c4f5189ea1c0c32d8f4f8a2638d42354f4d8ae207b2777c7071ddd3cd634b86ee9e67153c1d24f1583a60bda727c1d91c9d3bd604e80b29dcf01142ae81c49d8f0fa420a4ea3851a0bba74bc4a10d75398e1f584229c6317941a686e48faf074c17747d18b460f823e7c6c31d8d1c6e34786ba800b0194002871a8f9700d401c847c80a7014c25347c9873e1afa3e1c04109011efe0a380228f73199c75147b7897e3cca3dac4f91de91ebe0a58e968f5b1a1c78a4779857a3cd2237c50b1dcd0a2e0d68e62839706b471841a38346072a0d3c1a70515073e0d181ce839b068c0e64225834a08921cac389072911ae22e846e836b117423541a1834206d23a8c7790ea11d7e3bc875e8f3f1eb43cf476b8f861daa002c7d100091dee3e8877a8e4f1f44393473d8fa21cf23c2c7bf0f09122e3e5848a8f431f2c3e4475d8f961d723c1c7d70f051d3e3eb874e8eef1ddc3dc479d8eee1ed23c0c7770f011c963d087248e3f1e8438f476d8f6e1db2394c7b70e5114663e785188ee31f3c3b847238f9e1c8a28cc7af0a31122e3ce848a8f3f1e7c2454f4b8ac207460d181d09c971534725447b8976141c23d4e258d0a3892793c4c51e4d0e6601783989d0b06ac7424e538356394a726c2c91c9939060d68e408c27143430941c5835207120e1c1a903850e9e1c583a68cab118c32a410b88ca042a0dfc1a9037d07060d481c0837b06a40de41eb835607aa0f6c1ab03d907a60d581e883cf06ac0f341e583560792241c45f0905) (ReplayFast.packedGroup 6 0x3dba7a7c4ed030d3bbe37f90ba8d4f1a0c3534b6189623bba57dc4b31e9d07860d581e095f32be457d4b5d96ba2d82718c6871c6142ce0a281869bff0adc6ff500d896640327e7c36f1f9d1f3e37c87ce9e4712e47914d2789ea349a852c567214941b604e90b286f3052c1bc4f85895e3e120e5c261039540661699018a0bb178c83686e2884f1a0c37043b9884e10941dc905c9d970a340dc81b7219539a634a86910d8a3b2c378441588be39a21fac431075a1052052c4f1014a0fd2786c6831e1a3a728abc2db05aa193c33a5155827e05ac0b88efc9bdb0fa46dc4d9f9b3e08c46f648b98e1e0e1a44dc89b11720ac415d8d1c9173373c6fa82b51a51226e6f18d49055a37d244bc8b9112e196c44d51538a5214842d591390b4d22e632f865d1171454604085a88f2b198c3ca5007a00e1f6a8a7c4ab09fa196c38187958f2a11aa8a6c7e31d621b4a8a5c7e322933ac474e5147a1ca3d628a2c3490709449e2289126a2870e2c2998521097e11f435f81270ced3c762628f1ca283057c25347bd8f7a18b2703c0872269381670286191c0d44fe6488cc9053a328289ec60d085144ee1ac81eca2731154893513786b20df289ac38b071a130c1f15133a08638da898c19503321fc2897c1950fe144b60cb912b832a1ff2894c59f043d447614e88ad845e08ec6bc48a78d2e4472452c8a5085e10dc45348a5915a10c4452512787160e3404184c307bd4496227838f071a3f7a7fac38b071a3fd2891c195108d1b1e29c87070d8d448625e847ca23f1314230838d0d1e44760a184a68d8f1bfc38286f5118a2324425868b032a066c439881f027e1b1a865c2ef03b2076c7338e3b066d0fc606583f10845349e255851283eb349c0fa4f9183a60dac17b46db8b223e422ddc5670b7614e236ac6d509921b6a7a8c4b31ea13b0605185bf2195304e37a838697a7304c1be4bab97562f4c11c8b9e975708c45d54c13813a0d647604891802202b22facc13047208f45da43a9807e15541d445ef8bea17bc29c488f911e224429c511b919a06744a0503b832a065c81d4b0f961e2c6a88ccb7516ef1bec5bb5117813a3b02134c269043d2b0e285850f121a10fc561511581fe1902889c0ff01592eae1178baaa22300340594c13982608ec5d550a1807a4282887c51d038144362a8910b807a0702884cbbb045e2faa87fc56d03cd2ff62a88219170300dc0e04211842e43fa104c211174e2e041048bfca20f065c41350f7a1ee143c0ca9105833625ba881c57103d52f160cb89f097832f145e081fb17f92f160fb820d1789078629481e1004544062b681ea973744045cd81ff178144060fb81f1174d43fe2b690fd80a207aa87dc19712a543e61ab837ca1ef143c87ac95721e7065c4fd50f19206065447550ef8ae2079a766c05703c92ec6148865496531bec5944b85928a065c4f44b7d89c61384766421196fa08441028bb096fb2e141038b7ca1d7434487790d103de2e9c0fb820b173643ac5be50ef83de07c40ff8201178243ac5c050ed80a207a25c7c05103c92e2e5c58b8ea1d70144586c56d03d12be6285850d15f22c3457f50e9858e0cea587c6fb0dfa2c5a586c50b0a1a2be42f38b0e95f317942f18af895f7142c2868b1515f617a45864b07a1d22a441a58b06a1d30d441a68a8096331bec58c50e790563bf447450e586920df2871c6bb0e214386358867497c715c40f44bbf809207425c7cbe3048e2e3a5c5c50b0a1e0904124824f04aa2efc5c58057013203aa86fc05704ce03aa86ec04b04b615940e750db832a2a3a86cc19b12b5435e0ca8942a1ab279c0cb8942a1a715c472950d19b5e2ff41018ba6a19f131435e4dff855e0acc6954daf83fe08345d84d979a42080c6ef425384a637fc1248d9684a709141298daea19b028c12f822ca1970994116502b86ca40aa864c5e90dc536e61d68431082d33162f38433083132ee327829696cf32ec6628d19054e36e25b0cb6116be10c45b34cbba19232ec1598d08a1930a7414f8c9a9a1b4324159829f1a19432668e82a71b752d7621c8433087a2d725b0c42f086e2d822f9c5f3076e1082863c50707d6111c2ea90c5873e103a7acc6f71eb100e61eb854f00720e9a74bc4c11d2d430e25884310a25028608380a10045430625890bf89f2144a85ec05720e142ee21985e321721b7c24384890a263e2c20a50b98fce1fa43c58093082a121428950b7897e01e40928164a16b12c421e8134874b00e42a783d7074942ce01e80b292ef0c2417f830b12ed42c64fe90af833625c2856c19b12d5424e849896d93f2066c4b641f583ea346c67281fd188507d60fa81f3040a312a0facc5503ea3562855c7bd0f51293e527857d140942a6506857b1409349e10181fb041e30e267dccfb1b0608bc6934cfb846208e467d50a78b7e3f9a852c62f1d11428e00e800f016542862ab81c0837f156c0df509f801a02b284ec4691ae5426e0ca8aa4a13333fc1198d48a007400c35450978466336a84ac07f00e6008a849c195032e2552848cd110476371a847c195148132fe65f8233045e3432677c019026532fe6b5823b19dd32e6711905b0159324665c8cbf1a1e0adc6484cbf856a0acc65f4cb99b7a32e415f8d02a11b00ec099508b8a0605ea809c5690d35400636e900120254226844843b0882))) (q (ReplayFast.packedGroup 6 0x45268a490c2a4d70d0492752698d1a1af2933c66324011e5627c84ab0f2945268a487a4a4cb00840078130a4c71544930c0410389163e2c786bca4bf154c33e439fa02e0e7c0e2525d8d961b3436d8e3b0d1a1aea92dc6d305621b6292cc6c30db1495e2328463052d4956304923aa0bb1b94244905c969b49545a987051699495637f86fb1695494e3d689df0e0a27923d6c6ff0df62772180c3010f592dde929870516ed494e5ba86ff16f5494636d82208fbf1c343ef524f8b961b62926c4bd1da5492e00b801d071a038c211518589664612924d16b0c813eee21c8fb0889b11347dd416589860592923c3511eb1491627c86d89fc73f8c16a52438af618b2920cdf50466362291fc4f91d3948f6149810aa477035c224923987d610928c2c4f523091df6394877ca18f13d40da4fe587d63f922f9c45f0a160fac22385f3218d3c262858f08a46f0e8423e47b187d6236a300c26f04ea077c30085388ef71dec3d851e387d611147db50c7a18e478a775c5391c763baa7efc3eb088e3f7a91ac4470cfd48ce2278fdea46305dc2784f9f88923e7a57dc43d15f53bfe77f846a9dd3126c0a08ee8a45f182406b8274a45b010c1ef51ab89ee46aa7bace671eea008a792c57d1e490be61b582f89cd3388c05946ef9cd21bba915c3a1090548a6014854303413e36030821e8eef124c7c6474b8eee1d2a7a9c47d1ea63b42913c041037945c608e9170a44b130c82d5223835e06b4199522181ae17ec237521f80ae008a90ec50b07d6431c2f98e3b09e2486e0688e66a43347943e38eb122f5485e1848f28a42b0bfc818521382863c02787c13b06963c3a78cc4551e3148462aa85530d7d483e32e8f64a41b00ec096520b9fd60cca731c4491cc5482629285d6a40f1f943d086a2a3e30c248f84ea99eb23aa4781520589fa1e528f0c5cb23c23bb2901c5310bad48061a08784a3bb13f48ee51ff86920cfc1be51fd8fb6024c77651fb8e220e028fcc04d00453fde2568ff69f3701e40b144b7896e3e6a8b8c17522e101fe03f91f78246058a7d5c4031f55443e01e809d221e08b21cfc39f090547868f087a4a2fb128c0b547858b961b52399c7330e6a1e143ee917ca3eb08b419e4fa3885a3e8a1bbc1d30d2e0ddc17b4f0389fa3c0a8f9c10d1e0d47c62bf86a480e30e6c25d8e6b00e20f7a8f7c7d90f4247928f6c4bf22b547ae29c85d307da08a42e251e98cf213ac26d8fc1073e154c207500589f212cc8024e8388fa3a0c76851e5861247923a8c7510fb90dbe34b836f1f71479e3429030a2c70ec422691629c73021c71c51e58afa1a928f1ce3b09e1473e60b823d18512d0e8e78b43169539ae1c68e6aa3c33ac436a4ef78d063bda8bcc1d322f1477e0e9821aa3bb04543ca4d2d845e34b28edc54b0b49455e16d855322ad476632d86d6a3af1a5437943d5889a0f528eac08507c9474e29185350ced3f0e28d8fc28573374415c8d20a3a31484299867682cb410c0b251cf9686197c5b551cd8ae607aa8e5c5210a521692808d0110b493a1610d8e85044144f6294838d0a5e0e3c89e4f0b895a3c2a7c7c0451f1d2cce18583051665472628e85250b4d471e02081c2a02b113480a51c5810a087a805c041201530b60f281e700b615ca57ccaf91859470e03781d904353f4e1108fd323853d8661b8f60a387088410d856d1c5547061c3837d06ba1c42799c38706fa0d8c38843d187a23cca19bc109066d3c0e2568f02a37f04241794dfb8aae070a645cc8b030237ea8dec493092a0bca1dac3b500ee0f8a8ddc51d0a5a19da8a6c6c322993cd61b18f349cb714742968674986f055c0ad8c369bc3377430e8de08ab3156401f8e5aa37334346638c9f236f0a7465e514da29a3d628dac48f09e146ce0e9826ea313193c8c451b18aa615542414f619ec2331a8d7c1b3235b0c2469051ab87d210bc2f491a9a1721b928d3c3b507c93f8621790829f3b1c347f040cb81963e728d2c70d0709468e2ad81c29e7f1a0c79f51a183660b0a8cfc5530ce90b9e18286850f421d8c71282e70cae0a2416c519d9b1608e4680519b8bf6035c21244158a160ec420a519986ba184a8cbc4b309ee197c1c9514f82ae453a8cac70d1d25464e1a48f58926b124c49a5177a2ee36928c8c35d1efd463e386835d06fd46361b48710a3171b0c09a4fbb87620fc27b2c6851f750e4e21b83931eca144a8c4c55b0ced2d0e32d865d1685461e21b8134925f10dc49751858cbe11aa8c1c1b905b52cc68c1830506162cc28c1c99d05fe26aa8c0c493092a3e428bfc65d0dad45f636c8fb189923ec28bdc65d0b921b528bcc36b1d450bc617886d2a2ef35e43508daaa2eb0e3423084a6a15310dc2178a4a949f293c2bf90a8a2e713dc7764f47897e047c7a35171851e042a8b7c48d0936059284cd09922db08ec1178daa9c27384c1198da6a2d7147429285aa821704f40855169891a126c0b34f3789263cda0f0c1e103d5459e0a0805ea2cb18e48288220a2a706bc0d582f4a26b020c8a99134a2c70f941ef854f1cb54586026803301193bee2568efaa2bf20fc4208022a2bb20dc41a80228d57185c2bd8a4e80d7049c7cc406980d2000403546a58d4a121c355515b82863e5278ac3770d2e050c78a515990b6217401150cb90e221cc01150bb86e238a27b7c0d7089a) (q (ReplayFast.packedGroup 6 0x3f1e83c90169cb339647e3530d833a23723c7c78f06794c2e1ac83849aa7337c1538d528597193c16552c1828605ac96090ec9fa305040b5458d8d1a163435e4d57859e06fa322c68d0d121912671cce31aae07c468c4ce383fe07dc67146458c8e3f44322430182720c02984cc4903e230fa983c35b070942160418f0100ea058c09e9084a60b1bd4749420384063562981c1ed043d4c061ae91a48be7141c2f94fb783ce3b340f28529000e415a225c44b1f6d4bfe29385aa8ef7152c31785d68c370c6c18e8e748b0314f41e1861b072a1dec2c043d188060f4273bc03f1ced08962a78f868187025c12c84130186089297ec71900c54bee01e92ed059a02c40568405003204cc09592f9897e1afa97bcf37219d4a4e08192928efb11a43be52f58a5a19f2979d1bb0bb54bc6476865d11f94bbe29685da8efb1df408d52ed859e405a975c0811c5d4ba639b84809f23050c7c852e78dea0e1295ec70f070941f6022907ca0433d6c2534f778d2e0bda6dcd2bd1a4d131e37e84b30862131c6dc87890f161e8c3f385130992109a263c4b30d0613442638134957714141a290209483430c2f487a30f123aec7bb83f493572aec4d5819b14814b963458f7ea5c7416c06647878f0e1b62970c67124994b762d192dc9da30484768508f87b6433a55dcef3211e2aea864c4f7085e432296fc13d1d9101c605584510aea39ac0839281015201c409052dd89820f926e1c55b1b854b6e25383cf02d54b660d781ab05dd475e50989ff06a20d344f3836d140543be0f390ef23ad4b5e283839b081d3c2e32f8f0a927b1bec49e52d58df623fa329d2571c3a194c27852d3810e38da968c13d023a3b22967c65f06163c2a904c221043e06dc0ea8f7488b3116423d845a9133482444c52cd835e06b419e5279827e061a804d209156122668048ab2912f225c44c5209a4122bbc3318ae2a413197432f8ae4a013196c55648a78a1a229a743c14100a5396e28d9208916f396c7b645af8b5e3a1c46e4899916e226433188c49df7196c32e8aac96eb2d0c5ba8b490cc62da2774c13d1dd13a1e32d90089b6b1a0c77d4d298b52169c3478e8699e7406c694823319e51de620380b0857349e43bc82b885770aec68142a5854a0a6a682cdb505420ad46824db59a260aa46da52cb8f123aec76384890dbd4b2634782f2a49f050c179490f8a0a0d1492748f7868e43e21c0c3470701237647b88dd1de6243a963cea51e9200d40994ff18d1e0d5c0a182f3098a3b94793854d1fe14b1628d856d0cfa1aea961c36506f94b061af838491ef066c47b50c98bd20fa485c90c8a4f73dac29c40a1814249ea75cc68f1d714afe02e81e8921f243c0ca88f6a57b10643d14075828201d471b52bb8baa14e27a9c7cb1ea54ae62a586b6a56f1b0c37c86dea56b0d6411652ada362120c768840b09763e1a3e0c54f074d19961fc83c507290e5e23483970f8219921ebc3d725594ace008800901194ac6476819913d51d3637e8703127d151e2a382bf005a0682061c0c30e4a1d3229fc53f03414a4e1709292a55f07cc0d052ad8a9e16aa811c36520452a36546897d0336283a94ec10d201d2a3694e8ef31519417675d87890bc610640c0905ca44b0134827416f82de061a735c0830986141c1cd857508a248941ef811f015239aa7dfc1671f7e058a660ccc105660a9c6df4cc199960a7466052ab82060462165c2cb1c394aa62a686ad0ced4a9e009801901c9385e30e86231c2d4866380921896232c44383870316252c5e0ca8aec96232c443828b16a54b1c0c37e8a7aa5472bc437d8aeea5430654540529fa2b206548ae52998e064a6242ec1a90356086a352c87310b2217443782ff0d49400e2599002a00b1c0c32e868520091a9625984f90e06144c3d387a10d521a9432e907aa53b065450752198cba486294dc7030e0e29ca94cc65d20094a5e3838aeaa52b088410e805103d9063e1ba81731efe184c2528ec1031d4a4e3a2875b177e145c0d3529186d24692050c0a10311471e259857b1dda3a8435140a182d6059c0268035014142f601b8551038541c67cc80811cbe086a7eec46508be04ca5a9c6fd0e062d4a704c61f0c3a38226e8cdd102c53b2e7cc80811ba3397c1104dc385a6471a6dec0a51fb934ae83890bd0292063a23fc4bf08fd0a8e1ab8eca85370a6c6878dc3055a36f214dc29b1a560a746e8429b85360a8c690528f8d1e3e4220cc7891d761062833c4bf0a0e419c769528d8b7216d419c528b802207a2944c4c50d714a1e33e91210ced073e025824d039d4a1668d81fb19bd4a0e64982ab1a413f1e2b98fc699b333646f382b31a994a06083812aa4ff117c231867ca4fb04fc7aa4f0f8d0a0c0c78747398d2e1bca20cc41b083212247bb44cf8a9616aa0c1c5fb247503a607486e10fca1fa42458739099e060a074c4d5099a03a40c1527b827e06326b2c34d03923592376c6c90dd949e66618cc90576324a93bc5c304593f8e7f182d8a4eb050c34791528f9319b425e87c88fbf0d9c3ef500f8956403a91ec1752479431e25590c69f271a4c7c9516181f64582859c16f2165393e1b58e4e9d9706a476550e79052439a65cc45f197142d637f90b4a0bf051482f527387da1712938c64f0cf91eb63d689e486e70dcc7dc526f9d6249aa936c55b0cf9) (ReplayFast.packedGroup 6 0x21ac219852f0e0e12cc27d85130f4e1e842948521264e106c3078485028623dc7bb9135114e3c548e882612396226443d85d71c251216435870709661a740078021003a148400b91591e4a214404091c1068e37442bc86a488370d740078021003a005c1b78fb922b2124c2528f251f2a21420bfc5790afa381c42841378fc63ac448740e590360394384817f083604dc0b9881107d214bc29985370a521484242848911861b1c779835b2056062c4118893016e12d46628f8b01bd12267a09076890b448c7799283104504de40d80e50e1205fc20d8811026e052e37a9306826f10bc27b83e90912132434391a90d0e12240a5842f09ee178c09b84b50272144c09a87a3099a1e6c1d68f41090904de244814b0dda12c41d6842f09ee144c09a87a30f4e13343c48ded091602dc09b927d031a0dc440146ed8dda42ec40c931910191bb6401888d22722222264c14b06da3d0444344898692052c21784f71e82411474d8803016e12d428987a30f1210646f685e3090b4574444414b885e13dc2f490b90d8612148d58a4106920d3482280b708321e8c4558fe1098212d40a58e9b1015121621784f7090e12242898f8b1d8d106e40886ed06da3d0444e9077111622cc2f4834d0d0e20ec26486e50fce1fa43c580930a26121425a841b101e02dc93e483b8df622c2376c8110866229498c88ae8993132427c90c882ff039440d817f0dda21840ca883a90c3206c072817f1d4e1bb499186ed10c2065442648619022070c0ca884a8ddb2044430886b1d4e21d40e1887282ff1c24072881b10224c64452912f1f4605fc37688750bd2223c42a417f9022206c072870926322294897817f253f1c3c841c357070905fe0ca86ed109a4c640ca8839107612c41d681951bf2420c3d187891bda05fc94f8ebb0d0e3adc266879a9f474c643768fa3032a213441c81951bf2420c3d187891d7610641fa818109a21b8a841c4b1210643044584fa3a632218442f887509ee3e8c3c487a321861bec439512f8a5e14a4753888f0c291c2689793268ddb1a2c38486eca17313dc1f490b925961b7c3d184870a254c4626083e2a25f3bcc897819f265544be8978ef32651070e27b83e90d863bba072c81b2622070c072912fa25e1fd2072c1c3003a005c0729328a62306640cf819d21cf1ff47798826911f1c3c985481f8bc61a1c36f41c3911e4c4440f911f09ae050c26280ed0716003c010801d0a420d5c7da915b1d724b1c87381c30d7e43443588384903f065440f5311a25a207a8aed31911192ebe7c28832903f207c4478811001e14841ab9121098a449c88f81431f6a456c42f8eb901fe0704428843110b206cc5d75121904e32460cd8800911f3a9c4478811001e008400e8017263a44849888c91109a45741a7868710961b0c09a84b126654c460ca9121a63a3a9c447881f1022003c010801d002e209c43a91590d0e21cc361912110d61c3c98c885f096210c48a28134a243178c95b87e90126066c7768801224e217a644c38b001e008425e85070d7e4c44454c5072241223e44786f52615223e40f8ea70a5e14a430a888f10ea06546fc488f8a6614dc290852f0a521b1c37d801d002e03ac408852f0a6614a42908873111e22fc05f85e908a64c6c644481f902214bc2948f4120ee18544548ef31bf2066c40f86fb104537e642586fb109922a61b68f41262622a4779819b101522a67a0836d262637e477988a8a66b0d1c1be4df99bf23bcc7fac19b100537e6343931d069a17a4520819b1de620341ad8ff508a237e2989d31d001e008400e801710963244426915d105e3bcc34386c3069a4c4c3fe5333907212d489387fca0ef1a2c89190771da9448e34587091f05206e891886f108e066c779881aa66311a466640e5a4fa42ec07248a98336208a43ec13f204d21ee43d857b0afe21f243dc8a90afa21ea45ac8b50cb622fa864c8b12192232267ccd81047233e2997c65b0fa944d6261915b226937de06f8f8b1f45362e6c582331bed450e2839142914f11841c684bf114d1f5636b8eb10fa94cb613580e4872712ac1c9532b833a1ff2941c19b10993246218843310724c6442142a7854e324415082a9250544ae8958800a6531fb40cd87f0a64f44c43fa819d104d0aee14d932505763412992c29b0562341298fc70f1f41432e0078021003a005c42f90cb08624c7a991c19510854a7e0078021003a005c94f531d89f24c72990cf111d914c7e37d81349feb10ac2198ff510311f763af87dca63b13ec425531b902210c42158ff511554c6622a8ff4a62319c40955175897a1a3c8ba48638ce244fa41ec4bf08f9204641e81950336218c7798810a27f12fc98842a7992244fc14f82a71a4142f610c90bc82971a3c287814b22e92c9627384e1094d02ee05d8b249e7f06545784f2b80820b340de4e379c6e130c7954f058dee3cfa596c1271e092cae59586fd0e062cba595cb2d0df62caa661cd0d198d30d698c8cc302b630d298cc15702aa314a7ffcfff045a4c5e29682969fe7086c7f98220a62b45c40115313896a04d26dcc4330bc636e27f8c34d23550a56349829505e51ee63878ff08c0f181c3dc5311824e1202905d2c705264b227e7c34706ba0dbc7e7828d1d4605dc905530f824e4b8285dc13f2175479e256865b23cd3b5e01d8ed70259)))) (q (q (ReplayFast.packedGroup 6 0x8442a5808f0b560b741884061877a0f1c1e48bd71f562f62016c0251726055c012916900ce000c5de802d16fe07fc4ba821701de0aec2a1402d804a2e4c033845f09361234030820502b205a44cd802d17ca151c234874117ae1c7c077845f007e1f041e883bd17b203dc03440ef97ca12642468bdd0d761a844cf402d80ce1234012849b00c205a45c98159040a25d40168003177a06c415d8bdf24521d043bf871f03462e2402380ef00c5068e5ef80610356139c272846108ca015c04c8023007e2f5c2a08bd919ae1714231846108be0884928867a81cf00d40b5406785320acc5c9802580763f72001c02500060ab414e8bd1062e2f32001c45f0496009400182e1179a0c5c032c23917a1000e28a806717ae00c43a0871f0e761d6c3a2802503e6071c0d883a304da000c5bf8049177e068c2b28be100ca09345c4406596fe2f5c0328b7f09d2086c0e680e7083a18d4308837901ea246a0e6cb7f17ae125c2468bd907be0f1407b891c80cb03b407e8065078a2f62001c26d0006093412780fb1711000e0e681a30a2e000c02581a717122f340d7882e849f126424d824d049e2e245f0804d105e413c20e915317b203e43fc426d848207340d1856500962f841368b888747071c24c849b17ba15847a58bbf00962dfc5c4882f22a6087443c431182a21a7418840678e861e743a0871f03e6117c01f83a317b2160c5ee80390f822dfc1de80290092056c03343a3807e117c1e8840317ba15641d1856117ca0ef435085868b07117c1d48bdf007e158431085850b060ef43508fa517c9145622f8515255e00c45eb83a90a8708ec5ef451588be092a012c45f004a092e2a4854317ae0ea45ef402584961d243b687470e7a126424d81c705ee21545ea82e303e6117c23292af004a00b45c9830f02a204b2125c4990936071c17b885517aa0b8c0f9845f04961d6c39d8b5f1e9607445ee8515255e00c40148bd700722dfa5afc1f308be000402492af0a7e2dfc2a48bdd00722f5a42ac299053a495c5e6424b97aa0b8c0f988550496073242acbd505c607cc28b8855179a069c0018b5e90ab2f5417181f3035e21545afc24b03452156025804917122dfc417c03308c2119404c91f88e972e540ac8b82888712348da4335872a0cd422145eb8aca43743a585ea8577154c93f42b9887e11045af40e3802e007407142b1854a0c5c15342a585720ac46ff8c95056a333a14dc2a51a0a0a6a152c2a5057519ee2a6867a85630ae46ff82ad056232821ecc4f909660f6462a47f78fee21540ca882e8fef1fdc05f80d506b60634417813f1fe91fde3fb819d105d335e04c80fd083a015c9964c918e0e471a332c1431eed15062a086648c4f189c70b439389ee0e4a3bdc5b30ef5315637b8f728c97192c95448af871e22ba625d13d017d029e05392768f93141c3e44c49a24a02fa467c25f1ca6149486648c98dee3d9a461d2511fa50b9e09c82e683c74b640f148b3895a3bfa1cfc507073d22c637b914c83c307840f247018e0245ea457d24b017d22ae37d923e8f8b02143e242f98d320be2453c2cd008204aa452c1df05ed22760198fbc9127268c0888a36911b1b2c7c9488b80660274889488984d6434a443c3210b79203640688df033a254a406c19f101921ee511819b131d217e430885f11a52186843885f833e066c476485983f207dc98448518a0e48da41dcdbb05ca374a419c833107608341058c4a907720cc624820f1ab120ce0fb81f903f63152101c20303e207dc9424203906607fc101483399be083467248238a1e13c424d8188903716e405a48198a3a4bd2408c1ad001200740519056901f1a1c85a480d833623e2401c8031017067c73f48039cfa233a3faca350df628da3cdc35b01aa4112353c4ab1d5d1336099802302821eda0bfc347238102fe05f819502fd105e1ae838481cb1c0c37e88c8817f428c0bf912d109613e4072870302fe1a74408800f0042007400b914322be196c2669127107210c48618f510f461e943d3810d0f123ac43d08417017e20bc1ac837d1f320d1c41591f11065105e41c83ad082e134436b823d0da51336898817e88fb196c353441b9c36106c701417f82fe3bcc26642d38d7e0b4c23e46ed858e0b2424146a5a3a215f60958482899b0d6c072869d1dbe1254266835b06da039499a85330d3a148433a800f00420a5c93281c5054e41cc40344cda66a13261c5800f004204ac8e8848089170d1c244c35b06f9106e2348cd687033b542528ef082ff03940bf870310e505fe439881102fe4484245848910ea00840078017003a106c8ac80e5096613e428987a70f42483c42c870d06ba0e02245c43508621fd489c885e89130394010800f002e007420d91590d0a44840bf84b310221bf443984f90d86122442a834d026a432c21a91390fe9122620d80e50042003c00b801d22b221cc259848510b20bfc7948826890b0d6499a441b904e03940bf919510ea1bf489084b310e61b0c87c834710b23ca4757830910ce4c9c8f6885082ff448420d881110d610cc0728707096605fc43a887309f20f647bd417f90d605fc259800f0042007400b8e9322b21a1441384fb0a261e9c3d084848837209c20d8c9082ff15ec0bf885e890b21cc259869d07161a9435186570cb644fc433441b81ca1a74388835d1022) (q (ReplayFast.packedGroup 6 0x30a604e92b4984b066c0cb89e68187190c2b386468097012c2d880c298470e345ea80be983f17ec05f85ee9837006c88849798032002c059476d8eda08bc4bc4be9806602ca5f2c24d1a9d2f861f28e7297bf25440cb89f492d3066c0ca896897bb08ec6d64bd9a16206545df4bd7933634025eac44f08452f460b08fdd22812f3e0ca8a7e979b004c0038132977f065c4ac4bbd9a0608ec6dd40d981b2415a5d0c03b007a0a9a5cec1bd1e563e6a5c9c19515592e260ca8ab4970706545544b7f96fe05540ab8c5096ff30cc0ad8caa96bf00dc5fe90170d6d2c6e01b821303792c1e5838cab1af60aac6b44b07960e32dc14f8d6c960f0adc1508ca895ef3f1c35f499b845e08cc6a548ad915a33c41198d1c92f31db41198c9e925308ec68691b719850e5e660839719451f0608787c0924f082c68e491d8032002c056491b801233ba480c2a11741215601a812a905f0afc1178caa8ff333643fc82b5056e328a3fccccb057e348a3f0c5511cbd1f061838c928f771eec698822f1b251eee11990408f5b374c11d8d148f3b35f411782331a4641446f24787842a3b8a3bcc03703791dbe2628ee48edb32d411d8c8e8ed3331c1198caa8e2f146c38b4761850a249a3adc68519211d56753835d0b4e395c34a8fb88c0b0c9473a43738c0a1a541b9466586c619923a4c12702c51d1e2b990ec8e8b1c143d64741941a284437c8a12884f1b0c8a5842686730ccc81683388e2b1d0438a89008e871c1458d4741832a066447441a7960e069c57b473f851a0774177473d8a0e12f435f473b8416080468d472d85fe3ca2393c11708d51c7e9508a028e2b06640ce89e68ddf1b2437746cf89863d0a33dc08120e2086c2a8821e8c93001c0db8ff28c8b0fac3f04635a12a058a316d2b70f7618b2310c6c90679171614e82a11a99161e11680a7246116167118e908b0712646de45658e1e037432286bc8ac31b6c35b43cb8a1a142c30843a78a9e0f2c25385a5097a0e9a2acc5071e11151e26083de8a87155c72f454189a613543c383fa8a7b12ac806451789d6136c86245158b9626aa273c65d212500b601685ac89cb06ac0d6827088c303742ad929487cb06541e943db800e3e021e9c19b12bd0ef60ce89128747065442b43979a460a7c6884379833a24120edc1db05ed0c460048f70861f066447742d18ec23c3a167c70b07090b3618581150cbe33220e7c495039e3c42162c19d12290ab62a7854d0d7d09b60ca896e8497067447141d1832a28d20e7c54d0d7907360e686190c4a308a0e6cc250c3e307a0d3caff069e29f20d1c32906f9046e5cb8c2908d2306a079c2e1135503c618f82f2811306b423184610b72155c29c406584ce3b32014c21321d9000e231845f0a9a4382000c003173a00a45fe8003173a00a40d4882f1712000407880888003000c5ce8029006e00049768be500ca2f5c5ee845f093212340128b93179e1aec23482b70d422d12044c003173a00a401b800125da2f945ee806517ae14f422f8299059a0b145e78b93179a1a84234802f0c9223741cb80ff07862f62032cbdd00062e740148037000206a422f849909361234722855d07a62f644178fd903824bb45c482c5042602145f286bb01e62f3c5e682f5177a1a84170892880532f3c5bf800100062e7424d848d01122e4c0b4815900ca2f7408d803d01de00a49768995056e2f9208dc06517ba2dfc0018b9d000202245c98159091a126c0b4845f09320b3c5f286bb0d4227542348bd701de3912044c45f08ca126c2468041059a0222032c003173a15445bf820b000200f488681c51cbe085414c82c517262ef45e6815925260b843b3830e8003000c5ce81cd039e2e4c0018b9d039a00041648be500ca069c08d8bd708d2117c8b489d682372f4422f83a9034501965f28bcf02ae000c5ce8bd10da22f7c22f83a917ae11a4032802f214207bc3678be9039a0a6408d872d0e2a1e043b78399062a0fdc35085d90c722f72000cb930002069e0ab8bce800309b40f7824b17262f340818bcf039a0a641568bbd05c20c3c3b387690e8a1d6c39381a72556145c00081d0855b09b41258003173a126c2468213042a2dfc0b480ef17ba00a44a5426d839a000c5ce82d90ab6442a125c0651725073e27484e721d107365e88003173a41440d1c23d17bd03d624d848d02d503be22f8497091a0f8c1f284031f1d02260b5813080cf15840e7406582f22f42030c7410efe0e62028c54b0c7616a2001c003179d00b62a783de8053117c030400380ca07fc22f8497093612340168b7f02d6056c07a802904762f7c1d4800317ae2f741f183c712f100a65bf81ff036208842a1800380062ef42b6802900ce117c1d4854b17ae15240d0873f0e821db438f831500d21a741de83c50b4a18ec5ec402d80062ef40d5882f171203c4274849b030e1184028803303fe00b4033846308be08ec5ef83a917ae00c42a481a10e7e1d0439e876d0efe1d540d1839507ee02242b682170a9603bc0f4853907b609042d98bd9050e187c5f0408997ba0734044815122d20c5416886a117c902260198497091a023c04480ff07b907360e6824b049f0214058424b8066117c232812d1726055c4b18205832a252a0e6c0810161068e22f83a917ae00cc1de80ef17ba0f0c5ec80ff0ef103be028856d042e) (ReplayFast.packedGroup 6 0x62437d870316e629ba0c4c12300fe14244a888410312160c537836d147e1a1c1ad817300fe184c0cf904511ba40ac06a8a1d1fe22982420c12314da254425a807f0c2629a406f87a31d7606240b98989147e21045358ea714de070c7188a6120462872420ca3f06b601fc30984b51082037a4c4c36d03132f7c091c1890336048c75389d486d72da4753836a92d31a1c7f8418980fe184c284896916e2066c4eb89a9031226244e94189a61a0d6c0b9850f0c2641140c4879b093627240e189d90d9202941c049898b0627643438a5713123fc44e4819d0f36237252bc17320564c322c1c70d0b0501fe1fb807e90cf0d6c95e467d8d6e1a2433e48658a0a0d0c32e87d4907f373c11d8d1290270d7c96443ad810645421b5ca570dfe1bec5b5412393ae1bec4ec407f9026048c309807f1de627d44df83ad147e0dac909837d11ee0e14526833f145e1bd453684f90d5229ac32e883f1b0e29a241fc4f91f3a060c537914914c11aa60a1920a875b3bcc4fa89bf06b20eb453584b30d5229a4383883f14de49545368a6109f210cc28988418f4e1e849079335145d20fe3548359075a1b743f4c71107091aa677989f5075a29ac34284b3107e21047ce818314de2b3c5368a61069e13e473286c30fca04d43d08431241e293451780831e3602ac8b89054875b0eb485d89f4875b3a9c5378d591d4e29bc1ac837d111e0d1c5348a6d145e172c27c8d2480ff0eb403f8ef313ea1aa44df8a6b1abe29a49098a4d087a29b447b90c1145e1e9432e8b6e8d531f9c1d6cef313ea26fc51f83ad143a3bcc4fa834b0d5229bc1ae933514da29ac517867905fe19746eb46a9875a29ac342807f14d21c1c2598a1d07ea1f943d08f251416020435482ff02fe28ba354c70709662d843548a4d0af2114471b43ad943a3bcc4fa807f14d23a9c5378d5907ea1fa4049819911ba29b427c8eed149a020c2288e370b4609f4505407f943a3bcc4fa8a6d00fe0d5c3dc919514d629bc92387e31d6223dc1be8a2f067e1974455407f943a28fc03f80e9a60229ba03fcef313ea0d2c09d8a6d107e21046ac86871cca1f8c3f28eb10f421d8c0cc88dd08a6219453584b3241e3c3c5178a0b22e2020403f80a90202457c05b80cb00ea03a453083ad1499219636184f90e1e22e41c2833f068e0c6418b88ab0db228bc3ce8233054235ba39fc21104051a4e1b182ce87eb1bfc71842f98ba64aea15eca9b0bca2b820ddc5510ab61aea091c8130c263bcc1fa814306ae4b644328a89032a219c15e828d068e45c4767873f05e60be411382290d2614e4011812303760b5215ecef315c613ec5568dbd15ca22641a1930d24262b146c99213158a46540c18ae722922b62157c2af057a3f5a6e4c429017d2a26309881310ca0fd47798195153623dc7798ae51b7a2b8c9868ef31df62ab427d9213158a2a2457391951b272b846c3ceed0f4a2dbe758920095132ab41a18efb0966485c4558a890fa6456c75d849116de3152432c3f50fcf0d5c3c5c1431d72482a1facef31b260fd40ca8ae706ba4cd47798ae515722b8c34284b31b0e13ec5568efb05fe0d0c81893010b962b821facd871de6065455c8ef315c612cc572872d07ea2a6c1ac933517250fd60ce88dd1de62b943618ae309661a1c433886509f60d347ab81350fc61f943f3842b0e621e843c5920f172645c41a2827915123e64040807f01520434080802302f6032c02c807509a62b645b783f51589364e7798ea71b2611846c38ef3032a2ae45728ae1026e2a6c36184fb033a237448787d30fb63aec049881f1dda2b6476e8ac4826f1b0c09b8e309b7f0d1c45c44618e1e13142c68ef3033a065444788dd153622e413c8a890b3e02042308dd09b0f3bcc6c381951b7b2b943818ae29b0f3bcc7538d871b2706545734d879de61bec0ca8ae49abf1bd437e8e9314dd356637d8a6c9aa717a462a4419886610625b7c5df0bca17a4570923515b12b3e56786fb0dfa2dba5b8c36d12d120560548f20831b128c0c648138c26204c40a883f10822f7c0cf8b7096e73a9c53548158336204e3098951102a204c4b4819d16e30d6c46e8b6d815603324eac9d50e06275a5b4cb6d0e0a1c0c5b44b6d96d61c1c5b74acf96e21c0c5b94a5796da1c145b949bf83322372309ca57032a2b3c77989be8b071b242c145658b3e15922c1c1730a1e0dd47c185830c251b3e04186ce937f066c4df4d2d824a3e6a692c6c30d0e04ec1a78eb70fc61f9475887630da61b6492d90349a23080c41980371bf533e621b894a99e70354611844f19f233cc682c033020132966a98ca481a303441f58cca99f3035467c84a317aa0fac60d4cf981aa3d52679c0d50046417c7a780d0998725e48464cc189ba0cea11accf9198608d46604cc399863492677c09d1d2117162e28dbf1a220ad46e44ce58a3e4bfa2e2c5c51a460aa46f34cd7a132335c65f4cd9997e22b414f876c99af0a844564067849a39440334ccb800e004405942559b0e095463a4c23871e308a108ccd7199608440ff81f11abd335e691820b03ee311c1088cec999f332c691820b188d332e10081ff18b5330e1188cf8998308bc6c04ca9a33a08c46964421871a0e3c21080be992b33cc80d8231047a33f2619c38d071e02fc2278c3297d302745f44c3388423b042fd80a70845))) (q (q (ReplayFast.packedGroup 6 0x2423a1c42908b509563a1825495ff2ddc5bc4afd95fa1bec57f4409833a065448143ff87fe1022694c05b1a511d0e37f8742874f138c1d34e5391be06644b54def93ba1c0c4ed4b778e0e2dda6c0c2e117e11d2e3a58bfa983f14cc1c782bd183d35866b08d8104ae37ba5f2cbe51d0139460f381e50a36001c0e04c8388d201fa63ac6671d3131ce50886fb14250ab628382ac926706a44994c1791ca1bec4714be58a1e4082123ce930395090e1238c75048631ca123c24717c9301e10e857125292ca63df82f492734b5447e493792721bec49b4b278dfa2bca589cb29164d095612a8b12927b4a9453c86fb14ed24ee53a86fb14e51d363a6893d12752e5681b89e08123023404884c51d0d2de688c87030dfa2de258acc17180e11a45ca42558df62c52124c2550492091c6414dc980663a3a60fc38d1b9124ce2ad8c1e925b155c2ed43f987f22922033c62900cd0ae6496843b05711d663ac8286925f056c034492d925a10e4497492d926610f44964a1b8aaa3e1a216ca19143610b450b45e78bce178c2f28a1a9c9f297c52a842d14cd391e4fb89f90af627ba2f3ca75144a179c5334e458a02496271bc51f0a5a175a719c6830d864cba27fc4ff1e061e6475687350fb205ec26a91d8866f04ac9408336811700cc04580ac9c5b141c8314e1b95e23fb457744af8d8612ba302c3270c0933b60fc8cec8ef31de40de804102c5385e875862c9c0f147c97742c383660c241614e03897e3b9c7e392f8914b1a644524dff869a3d5a1f5c44907d6486c7844dfb9bf627742e889c09bf7172c2e689c49bef198c7fd89e09bdb257c7f6896e9bcf04248464dd78d1e38720a0c0a90f6e04f40a088149ba7247484643d1a0ca418c0a392c881770f4453640b9817202ea6e8c31b06420bca6decb6107bd36de1f592d68ae7117c2b94b3f8bca17a459f4b7b8cc6197c5bd4d938a0a3a72213c505084d2f7e17f8bde83b71a640ed4d87817e03546118c4a9adf006c84f4cb98162141c65c4d5f9da6391a6acc6c3121d10662f184189a2b0f342d241298252141c9154d13895a196c2c04cf385f2103a5efc4ff022e3c2a430c0ed10c12ec621790b89133226480443b988420ee21ecc70307b107f614f81fc86eb1b241ba4b738d962ec244ec0fb1139073e25281ce94af0b248c443d1897e295a01fc03f07a117c62f885ed0bee02fc29c49d390ba4822300c9d30c01230e42e88c296e3130c96d4b6f8a4e4b125b5d2231ee91cce280873296d313f48f34b6187164212573c49f1dd10a8e1a382a295cb12c46fb41fd83fa4a4a571c1ab1f6d2b862a992f291331a7444c44af895e47722f7c115259d17ae71d85ef23d5104e209825b0bd52b662d5820282ef05dc1f78eea959f034c4e992e2958b0ab42d24ab983a6393c3e5907904352ab608f923c95372b6c2178ad28d8b1b143794a89827e3eca537c38d071e37220ecc7bf237d05360a681d905e929b67338a1c8fa302143e848639bae34541548db6874b13143388127261e218c0b18f37074929ae05f844f0841298605f850b22e9295e0928850949b141c7e34a3fa54e38b21b8c37101c206342114a2f897a19c476843a5874a1aea2b9c573143b117c3e48507141738ec93d49f58d1a3b6c71d8f6a93b3021496e49d787e233ca085c11f0215275621180be907720ec6ad47c39dce1f0a4e9c1ab035a09ba4e4c47b0b5126fe2db85d6935302fc82a416f82de33ca078c31901e12626347924e8223045c088899c9127097410d47a7828201b40b546cf832a2332354c68f1f2118b62538573257d17fe08b88928b033cbc235437586ea157e0b9833c8a070ff420284f088c3157c2c042bd8c1202fc2ff41c38d8a3e5a091c0d51cc5029628480a481d30384719407f82460af403f8ef313e901fe4df81c300fe184c15e8a6d0a0203a495e8357147e3a9c6df8a6f145e1bec1b5c5d11a4903a615e8123038629b403f861314d61c0c78c8a4d086e43043d187a51d763ac41b58a3f1cca03a21b5c2bd0e0601fc309850106ae465447b837d14de28bc19f86c322fd070e28182bd14da11847538a6f0d8629a437c8123098a01fc30985c90a02070c53087e7147e0d3c6928687145e42d403c836b1499140e03f80b088c326fc8e082bd14d229b4535807f0c261724091833f068e176451786790cba48646f18a0b05fe19ec51f81d304f6287215ec2bd0246140c3dc84608a074c340918ef3032a140c55c8ae3096636f457282bd00fe184c78c8ac5086e43043d187a71d761e849078aad068e4c041be919315cd140e0918195057a01fc3098503232a4c347798ae515ce1b0c1ab8dbd15c6484c47b837d158a3bec19f84371d6643021b5c08322c50af6986836b02463bcc03f86130a0618b4354819515c22b945568ab90b920d0c3678ea715ce070c361868715b21b643e987db1d76024c95b9173057a062456246cf955a2b94571889909661a1490a46a980fe184c091862d06d63bcc281835724261aa442086c90e7206542ef8ae115ca2b1457185c908723bb485592428c5b0dac7798503068e23dc89b819515c22b9455c8a9b0b9210e44c48ae703861b0c15e8687069a2b6485a862d158a15e43674989868e0d741be495181320402420c7112105160e227919a80f301e48fb418981064052091c12314da) (ReplayFast.packedGroup 6 0x5cc1c08ef11e8234ac24a849b083201fc097867902e2045c6ac8cc9067233441718ca68833141c2de8e4520c50ce64d58433134d05c603f81491c6a349a0a5c14b08723cb20a5c9c1086626f20a2c48b018e0514948899c828b122c0638369059e267c25989a109f61c143cd8f41208a26644c180b70866144c3d187a50f123ac466284d1121d031e0a580c682472d4c5a840c783363d0409180c7028a361c1b6835b02e227944d8882113a2033443389e30966483c75089c682e33b7c24a903306b6122c0a284fb10ce40040b88339069a10642f489690dca1f8c2c58eb10292119c40e8b6d1389119e1a18e9d0cae19748318507138510664e7816f13990ce64c7816f131905c640489af019a1b0c0558ace82df12cc3964145889e05bc251814513ad05be06a817102dd052627d807f0a7a356439341239e82122c40289a3100e260c1b6899306b61e6c066899912d202ac4cb4111887a15ec80140c7891613ec088817306b60db43cd8f412066062c05b80c706720cfc0cd86110246277c4d589dd131625ec4e586fb1c01048e13d8745083104460cd87110dea122c27d836d022201fc25e817306b61e6c7a08edf2066062c0a480b7018e0ce419f8123017e143c23384eb13be205c5b289cb019a414c4b48ff31382141c83c44eb84f6106643d8991130e172c92c84190fa5119e19f845f185a160c141897f130225cc2e583f4824726ac13d89848223122c388836d0dea048c1ad879b1e823b7c82284a3016e13ac08885ff08ce25d44ef8f2f16c9048e255848b0e220db437a835b02463d0476f9045094602dc2758467022217fc4ba89df1fda27724bac4ab09f625d47768d27132a10ac4ec497589561e8c3d28ebb0b1611ac331898f1c623c2a2ffc99d12ea268a088c5ff0222045c4bacd291331119e388836d02e60d6c7a09033208a031c19c8edf092a3b84233812f15c6160c4ba811713750ce67ff8338937726ec0df86b1040609ec4b949bb8d763b8c153831f052e38dc3b649758c2225d44c189a3167e35924cac99513763fb44dc44eb89d626aa1face6307e92b3e4c289a7134a17a45d846c586ca409c567902a83af075c13086c48e8b185c3a2405d842a01726acc4671bed34a637f8db885d30c141744cad8dee32b220ecbfd1a510996132841c8df31be46ac40d181a22242570c34715c13b3e1a3918296f309845bc4c758d1231d2725c3471d9d2df61a38b7c9a230d1c72542d9868e0b6216dc34705b50b5e1a382d685ab0d1c16a4a1b8816286a15dc347057500961a3802497a30d1c72a49d3868e274a266c4cd025527d624c89f482ef006c0bb4b9d868e3cca173c34705cd1e3e01a8bd08a830d1c5ce44cb89961502366c6cd0f1d20be15a882e96e71a3478f4b6f8d1a2dba4dac3471fc5236e1a3915690b307bc68847b1838e216221fcb730db61aea21ac6cd1f9503a646f9089087e10d44da80e913950dc621990890f6210ac219837111b53cc647188e511aa1b0c6ac87d31d76207c81188da9e5f272c4b489c09e5b10bc4e5497b93be0d344c545838c22277c4c5897b139617a46b244eb936236e44d341838a16060c910844f0b06035c24b84d909d634147344f2988a60402424c849032a21c2775c2c51dd5028609f80a09d73050c75c4c5b886e3aca091c0d50246128c7aa4c4f83d6080a324c07b0c9107ce6278c4703e6316a792c73f21fa333a790cf21032a066447f4f2193fa067448b4409881227a40cc88ea9e37110c0b34f159e2a066c0cf88fe9e2b2564787c19d11c93c367f080ab14bd271e7f080ab138d3c2e53d8f058336279276ec94d128a252c76e894e81c303844754eff8d861bec8a78cac81c3038447a4efb9df643ec4fb4efb832a42b2775c9fb033223f2567c4dd092a2b3a774c671097a1c6a772d03b2236067c0cd88e69dab06544a94ed1833627da766cec704da255a763c19b21e53b060cd81970a2627dc21e89ee9d67174428285130f4a1e0c7588fb115750b160ca82c4877b06541de4e9b845e351a094c6570cb604a403f418d81aa06340914e95933636b25efc68517bd107e380841f205d3a1e0ab876c8e671ccc8454e338df238ca740c9bf1bc9344e5598d131569109e37b84269a271bdc689450189fa140273fc5cb0ba22b42599cb3313420bfc4d74e7d93d60bfc4f642cd859a29da0ddc1bb1fb1398e755925898fb03f463e42cd946a0b344ab4e57869e26aa5b4c5cb16d1036681c80d89c8b3f0c30742e98d0a0ba2534c12f1462254c1668a689bab17a46ea4e338b923912309c34f05fe3c12280c5010c25160627e85809aff13f48ec4cad89fa196c2568f0c961712b47194b058a3614942ed40fb81f6489249fcd7f195a11a46c44937927e24da581cb030df62c124eac38d071e2752584cb0b0df62c2249fc6ff127d390e2cf859d01192cbe2cf821c927f1c1449f4b1396261bfc3828b2e9b9b154c95c4b659316066c50f405d8aa2017487f4b6396c61c0c5b245718ae2098474a4d4f86ae072a694c551042a070400380411e5a440202ec56d161a01746944b798ae24a2c7f54891800e22425bbc2331a9d1c8e01e891d02560e7a38cc09d0bb90e0e95a8382883b159c20e8e4280a71c8c38c404f809e014a58cc03723452c3e587870316311ace0fd81f71b99024635686b31e62)) (q (ReplayFast.packedGroup 6 0x5ea1d8caeb1dda2b2a1cec07d09f62abc5598aa7068a47820a4c189029109f603e83e4829304dc03e88990336257c4b7896b02923ab43ec9200831304dc03f84ab00fa3a9c0c4870f04fa072445c84c52616163405281e70a821cfc53f8a911fda2a3a0c4cea7026e01fc255807d09f609f40e48189156a2bcc08b83430cc60dd6757846b09aa1e6439a817a8313131403e84fb06ea2acc5758abf022e1a1c1ce8aa1226e0cfc1d884d309aa3bbc56e818915963bb47ae87a315aa3aec7c4923a876301f427d83e715ba062456583b11dd90f9e27d84331a4e0ec63d2873102f50e7634384ab0bca0d347188ebd0fc610ac219843d0b162b74565846d01060ec41c8854686eb12ac03e84fb1fda1b0c5578aa506ea2a4c37c87d30fb63aec049881f1dda2aac0c48aa686eb1a1c2f2834d073a3af213ecea7026e01fc1c081c9895601f40cd8ded17b105fe4898703122904de0bf8347231e065403f813703920d1c03e8913122e17fc48a41c982fe04dc1a38c13032a0d1c8c78347226e0d1c03f807d09f609f41ba807922e223dc0b8837d06920f9c43a8af31582196c34281c901023e640868f51049722cc215857912a2040490f821e839301f4560868515462a4418181c91ffa04340b18b8f04950f9e255807d09f61a0c1488aa110e60f9c011844d12a2020420f444d8856113c75e85e915b9107e55083ef84f22a3a1f3c87300da01d40b18acb021a29047ae8add1f3e2b521bac27d00fe01f499a8349083e066c4b882918cb617da13ec34700fe12ac03e84fb15e221bc4368aef153e1b0c1f7807922e223dc1be8abd06921a1c09a842b04fa01b403a81011592032c5208ada84fb10ac436886f004625440418ac9086e205456942778a42307a0eac70509d506de1ac834705b23b3c16d8291051e06dc5b5905500de07544e9827704de159c7e6422992d62584718895c82ff05fc09bcdbf1d4e01f41148137032a244437f8916826f08a40ca807d122a3a9c03e891712220dd413e8137090a240a09bc07d026e241a13ec3571d7108a60ca827c83bf0d647538ea322f2392c0ef85711fb6233c1148a6f0cd109f6753807d04fa0ce619c8aeb0dfe2bca19cc7050df62bb213ecea7068e01fc255807d09f623dc13e913707ce2afc4388aeb15e61a1c26287a725a201e455085e5069a3af42158433087a0ce40118acb089a2b721f3c4c525a20d1c89b8ea700fa0f9c3788aed04f62a8a378c7a700fa1b0c34386f1153a0d3437087e31d6201f443588690d862aec40a8ad08de31e9c03c84ab026e1a1c361807d09f6214c3fb8023266a0d2409a90b508662a5c2268a9887cf01f44d58ac1152a1b0c2f286f107ce1b8a378c7e31d621be213ec41f11ee01fc2558ea700fa066c77d8bd912c21b0c13e86e5890a257213ec687033601f427d85e5069a3af485a843312c60dc47b1827d12b517fe32d837d069217de7548179084d17265598bdf157d16f69518703164d160e03e86fb17b115666e18b1902c514f603e8ecc89d74a5c57744d18f2e4a740b1446792be2f7c4b0441f80fa441220ccaa717be2ada1f7c07d21250f9e1a49334873b10ac42b90b508662a9c5558083076211346de4381898a1e9c8ad814324ea4b1c3478ea50032002c010810910262ca45b781e886eb01f40cd88cc86e301f40cd819512cd0ce6294852f0c1a1082171c437218109964d587050e0e2d5a03ecef300f9031e0638703018e1bec5ac40d986ca0362125c1791aa9001e00380130999063e09f818722ce0f9a0b8c1af0a4606a429a867505ad01f60cd807c828b05145a78707169505163828703169103a624986911d05031e5ad86fd16ad029606e859f252a156c0e28b5f000e07b4894407d86b60294074807d018e1b2416787df1bdd01f607480a50dea0d6c03e848b018e1b241678f35204a1bc46f786910bee28fc14b818f06e9031e052807d018d03a6052835b00fa1c1438380e9059e2782074c6ff1e1d02961ad807d0916029436482cf06da05143ef817101d226ac20c899c82e3122c05286c9028a1f7c1b6835b059e01f40ce88e311a6238446a837105fe40120a2c0a500fa05140ce929111bd05160ce81448297117c2ac41458c2e0db40b9835b0916029436492cd059e01f428784fb11c6234c3f688e111aa0d0c25986850cba2f7c17f8c9100fe4a6481888d708be3bc48228ee1085642242e384bb09464b5c28383ef20b62f92052c07d1e2a0db4052814500fa092c03e819d11c205bc46a4145828a01f41254145833a029403e88e50d861a9c03f84bd06da23541a1848b20660514406814b069a223c468414b8d863d5c3f18eb11b262aec32b8e2d11b1051603e88d511ca05cc0a28f3111a1051634386c309f60d3471883f5216a1f8c2e488d71d62236483f8d92818f067460b40a580fa122c42f407d818e4a440cd80c706d20b3c03e8def0e0a1c1c4f0407d86da051424580c706d20b3c81c86c90a1e13ec0b8817307023bc43cd8f41208a4b342ef84950936128c05f814b016e420405282e308320ce41ce807d20860f7c2b382650c1e4c5c1ba441993b62774598900486730ce420c82ff0d0a4a6408889b8883326dc57289c28673273c4e689b30cba1d6a171c9ab135e26b44d389a50686107a0b8c36d028a122c0638369059e40e4364850f031a) (ReplayFast.packedGroup 6 0x4b6445286670a721a3c17b81d3037e062425e845f06fa484c0b387b7063e0c8419185a908ee02a406483f30c0213c45ae845721a230645c6818113cd0f561af868f066e050c17b81d307aa10764fb828313cd0f561af83370286229434782f703a612f435d8435083a29840c4805d07aa02c221ac7c913910f561af8143114a4b641be92130f6e0c7c2d480c90a960f5484c87bb115a0ad40c08c6f046631a21eaca310506280219bc35f25b2017427c83370cae0f544fb89eb1282209c90084b50fb6024c77287d11d8210cc06b89f287ab3b9419b865706be4b6402e84f9032e251c3fe895912a648043e987db01263bb44a580d7129e10cc82e40d78a16035c7b783d509b213b430343f9915629d219bc35f00ba13e41148507066e27dc4f589fd128227c41a084b50872401c71943379dca0d7c02e82290a0e137426d84bd0d1e1aec96c888d066e0fe494787d7028e0c7c8d988670f8601ec8ef43f9832e254c1418942866f176425e8435066e1b6c7718197128e254c2e5889a866f003c1c5833709010d2e204834b061d0b4650889fb14ee291451182d114a50e4e25584f90cb60e4c36186830cd23d6445881350fc6162c0da83c307f10e4e52a839314bd234667c894c919f284c4fe8a4714f228941688a54918728cc5148a37145612cc34186c3230d0e765218a39147612cc8149186868729441718a5a85230c1c17d894883f312cc1a484fb00fa0d0c32e8195084e0a445608a9115ae15fc17d8685073907c66ae81f103f207ec6908c59217a377a459c303144e0c24521430385f60c0c519487b9dda037c5244875978a2532439d06320ca051c17948718352474c153486f8e7e2e3c667486b8a0e4be23e8c4b5217d0e6e1cd84510fa121a64f58f851281219e06b89a8901f254c4a4880f1295215e4a389591a4a2522410c197138520764a991e5128516462c8821e8e7301f451b45718ae21ce240bc07d11dd204e03e89588bdf13d42f7480980fa254a403d07f13dd11162228db6900b06744f647ed829223fa3efc19511f1121e24392b68c5b394c0cb862c8f8f2bc45698bb115b51e663cc830905f62af23cccaa506062ac23c9cef31dd51e260a48a348f0b1644934467d8cfa1af23b2cc2f183a11a45cc475f8cb622c23adca27069e27aa3a2c077234d1c9e0398fd08ae31c9c481834d0ae11ce649589170696248239acbaf0ff9163e35b88331632080a260c68d0982163a398c3091ded1bfe49d87310dfe29ea186c30d060e28ca256c4ad06f9156626285590d6e1ae485e87768e631c1449d4727869e15c2383c49122f91bc60a489fa8cd31a0c32d92071eb118b60cf89108c2706544b042d185a212da2ffc4331db917de32e8f388bcb067c4ab45c99402283c5039197140912b61ad8ee483e707cc1008cec88fb12b423e45af9df23dfa2c1cbad172211a45db4571923e0d4448342f18d061b0c37b865b05e23fda2a3c19712890c06180834d0eca3d5a29ec301069a1d8c3f28f5889ff12cc90b44e7877a139a275c149141d139e47d819913f113564fb84d3833223e2233c433088223d2226c44d08cd1346768896a88cf43644f3444d984a435a20fc19d12210c3e0ca830e88334a6c53b870514e10fbe259819712b22524309895687cf139c76640e381c6312a1e8ca570c9e230a1e4c3450f09077e16d81df05b10ec61638d5f090109de05f80d704ed077e16392e880bb0d5c14682ef16fa0d1c911845f0ce23ba40ef805d05ad0e7621b900287030d8c36487390cca1a5c28681432426456c72c86090c590dd604982e286732594171896285232a9c5669217150508a625e83d08313050c409417f845225c20a4c19d026f06240a4813700fe16bc0ca84ab00fa2414489817f122a3c4c5ef8fed06863ab448389170fb2465436a85cb122106260ca8ea7029204dc03f807d120a245c48a84ab0df63fb20a4c19503120a440a4807d260216f20c4c1951d4e0a4403f8189022e052437a813700fa0ce457986630686403c3cc875f06ea2b040cd8971098a4c2c2c680a515220bec8d0437582923a9c03e833915e604dc1c0858286730a440a486f5026e01f437d83390a7a1314985858d154202941f74339826e01f41c08ecc8523052403e82911d4e07560ca84eb03aa1c0c5744291829201f40e4c195067106260a4813700fa065455986fb0e062ad47538ab082f72d3475381448293065409b807f095601f427d8189029219e444c81c9076205ec08b834306e905ee03e81c9076205ec552829126022ad2148c07d156213ec36e82910f260d24181837d14fe0cfc7cc810d1a250726255807d232a0d5c1ce81170392484c1be833f1c360f2427f8af2879313ec255811708d6162c3d285130f8e01f47f686831b6a2b2c45983090af20f0c1e48a8f010208847738c5e873b066c255807d09f62ac44af8ab3156a484c3618683154e0d1468987d5021a15fc7cc8a7e829301fc1ce8117026e06240a484ab00fa13ec44c846b0b163ab43e387d907620f9c7b2920113550f9e9008ae887631724577439d826e06240a4807d155e01f483d8ab100fe05ec27d88990b92324420c8083068a172c36a84d10fb505ee03e819b08ce424a0a4c14924260d5c0c4813700fe12ac03e84fb11320e7408b846b0f32162c39a87a507623abc26a837d067e))))) (q (q (q (ReplayFast.packedGroup 6 0x76c14a84bf22b60d1496c8177232a01747fc872702ce049422f84f9077a06740ca93271e4212cc48289091cce1b0c341865d10ca22ac2bc87d30fb63aec04986df05c6144c86185df121610ac56186410a0e17545054183a1262f6473983410bed035e1ab837d17a205dc8ca805d06ae035c1be833f0452060c18982f305da174443a42f386ae0df4849844d01560bcc249849501e222b41868309128d0bce28380a908a64b6422f84c90f7e0a547419281099a0424179849d0d32282c15685170c820d4c19e43138b8e0bb627c9093089a2f6425992590fb21e843988e728453060c0bb80d706ae4b648ca805d08be050c25f8aad0f4e484c3bc8fb521060df485b833f05ba07743dd889d01fe308c0a0822913ce281c50281810ba210dc6434229a5b2308c73380ff0f7622b427c82290c82434410185df17c617ec72c868105da0cf465f86c106261f4c3ed8ebb01261b7c1a18309146d0c4e36c86d70ba20a845154229a5b218cc13a83b9161a0c4c6718e4f06a210b20eec143216e12fc7da87a7155a4b6431e86310c7229ac0ee8b05113a09d41dc81e910b20bdc5038a1313fe475c50486812355077696c8814830705dc8ca805d066e01740bb80d703ba0d5c1c2919506fa4b6422f8143097e3c0485b8aad0f4e1de47da819505ba428c7b480ff1cce08a4456818306262a345418a850966316a189d0eb0e8e0bdc1018ce3094218cc237903f06122a6a0c1c195030609d413785df0c660c4c5468a8315222a1c21883d8862706546d78e5905da0cf436087c709660c245c1903f1d6508a696c84f9160a18c431c8275077207a411482f685bb12fc7da814325b2117c619831f01e21edc177849d044e1d1a114c8590d022a0c5488a87148229f20eec357232a0cdc96c84bf155a1e9c8a1881481af05dc8ca805d01ae074e27392b10e2a3c841a081d281af05dc8ca805d01ad05de1b6817700ba2e720ecc2c907610626507828314e105de0c4805d212612cc77d85cb0452077416e84f906ae47041c287110a1a1a5c364836f02ee125425d9181237a24d418982930bb2111443d88a704261e947b08eb1083905de02e822903ba0d5c1c287110d921a5c96c91c103123bec16e84c9070205dc2228ee7079213741ba84810f860c440ec88a6888b0dbc0a390a7115a3b643b6815704f625120a3c35725b20ddc3eb91df028e0c7c03d8867236510764a3895512a625341a0870086270d5c0ed831306f907760c481dd1df50fce760894a82ef132434b850d25b2141c4398fc323760fcc74188510a3e0a540bb87be87e7141c264836f0d2e0c4455c8fc323763a2c322860e87ab41f42be43d39dce0f2426d84dd06ea120418888a71c3e04243eb91f486eb46ec52b92ed0fae1fac19e42dd86ea0d5c0c4805d070a0df4388850d0d2e1b241b783d3092a12ec8c091bd03b6374416e8efb07ca066c0ca83e724021e3419c43d386ae4b640c4805d09f20e0477d83e50336065484983e7240212cc3ed809301be42fc77689650866258c222896687933b9c57b43818bb2141c2648e371cb641a4908906520c614e471d81750b720cf21bac05d03123bec1f2909307ce11348f7920086a70c7c5bc82ee866f0f945ec909309fe1132189cdd105bb117c2838f09110e183a114c1891dc9074e32e83091e71062602e80bb1081035e1de819d032a3c8438a84b3242e241205dc4bf08be143436483811971017694f836d0d2602ec0ca805d01ae1a4c05d8efb033609ec4ae405d8d2602ec0ca805d0d2602ec1ab868f02860bdc06b84bd08be13e40c48aed155e0d0411486570d761e1c2b682dd158e0c4c3d28eb124b239fc0e9843486270d5c347814305ee12f435d856d033a0b8c4888ad122b610d216ec1430d1e39e470b8a8a84530d5c4c48289097a08a40d98a8b03a7456c20f41898d2613e41a2819d0b96062477687a504f63ac492c8aa2831309ec4819213152d035e02e869301760d5c25e868f08be13e406b814303121aa44528289032a074c5768aaf15160d040d982290cae1aec77184350bb239fc5688bb524b22dc43ed8375158d08a61a08d930fb21d748f982c083a7017434980bb01ae06541ab8143114a1aa40a884bd0d1e172c0e986bb1dc610d4114828314fd08a62ec824106ae1a3c34e82dd113603c43dd88ad06a61dcc3b582830625074e0ce834503120a2435484bd09f2195c1e487db0fb2024c3ae8eed03a624149098aa683a7050c0b3810d058206cc38a92131505035e02e86930176074c77d835725b21a4c11480d707a508a61ab86930452141c5ec86f90fb6024c0cd83391cf60776141844c81af067427c86572402066c3e987db100225c44668ebb01263bb44b180d712ce10cc2f184870a25074e3498195017702ec0ee81d3017612f419b84d5143e456c13c8a0c866f02ec0e985cb00ba0cdc1a083d504f628921eac4f924b21f4c3ed8ebb01261f3c7768a172426102219bc27b142903262e58e71068203245df41d38176074c0eec9f704f627a20e9cefb017601742e58e7106822f64064c4f924b21f4c75d87cf0a8d02ee347835f066e050c17b81d3083a017419b83d50192199c32b835f0d1e050c17b81dd114a298496c83f30176142c26992b124021f4c2338f210332417447a43f380ba0cdc1ea80b10193050c530866d06be) (q (ReplayFast.packedGroup 6 0x74057414b842203940a48017017e0e340768c4914d648842ef87f71b0e428c05d807f109a211c413814b106e117425583d906a21ff47e28669224e0f0441c42118292212a072c533002e148429785370a521bd436382f7118a22fc10880e485ef005c05f800f071e0e3400e87030df622f446392331fbe02ba108c5f12331067e0cf90e6802f428c38480bf0892108400b852f0a5214dc007802113aa219c753860c802f0e3405f8709244231246c380ed002e05448518c89029704dc8834017871a02fc38492211892361c895838d017e1c249108c4901da142c00785290a42005c88f84c503da1c3c45c8385068e19ec18e831b038a428c0a581370cfa37e4108882a85e71fc4142884285db02fc22385fb0841038e05f80e3088e22ba174c3ed0b6e103a173c30b0cba1ed2157c6c30cbe12ac27a87e30fca162c75887a1230a0abc36b41c78f223ab475d87d9038d06d6215865b08ba3c0c0da8153077e232216ec7a30f4a3aec75881c78d863d648ff8d7e82cb12fc04382211dce380c8218e2702ca0f847ca841508ee11620aec2e705d23c8c08681c70af23e340ae42cd89f2462a149c29305710b1611e82331b0636243508d7084b7362c118823d1b5909661948c9484af095c66d825918cd095e12d825718d10b0617b831705e90ae6702861f0c4a3842149c61d0c52382a0c4c4e70dfa3c8205dc0a70dea420a053c0a703120db405d8293017607747538fcf232a0624053814900fe1e2415c8a7714e6484c7cc8a53021a2bea149d1ed1d9902ee05381dd1d4e3f3c8ca81890582484c05d81490f1229dc5088a7303660c243bc82928583029c1b68ecc852716b43558d1a83bb029c1b68ecd03120d5c05388f725b207748f6915b1f3205248de891b10960a4c01d84cc83bb23dc3bc80a721060b0438781dd029201fc3c4867914ee28440d9865f235907760c4908305821c3c1ab837d11ee1de490980a706da0b741628195146a29dc50881dd061222b2162cab3151e2bbc56581b3061215fc45686391a350b06053836d058229cc1418a10858306545758283151d0ae60a4807f025e19e41664241825e0a920c4c189014e23f42f280a70f250626053818380fa0b12053c0a700520d5c0c1893d257a1bfa0c1c0a706da00a438186fb03064a7c79f41838052029c1b686fb0e0a2c5a053d305005101765bf8f61046e30d2014c36d030646540c1836306fa01740c18ea71f9e19e4446814900fe05dc1b7818906c600a425584f9067e4b6405385cb0daa1f6c3ec80930f2e1e846938eed10d21cd48638e73212610ac21983f3032e0e4440e894f010a17f42cd83e08313060c01483631d3e1a4c90981430d2e017403f81491f9e0a4c33c817706fa03c40c4908d1f3106263bc81890b5a293c74d8da683070d5c1be824106ae074c014805d00fe052427c833f068e4af40bb8bd911561f6c73981832126024c3cb84af06122c2c69390c7089a0f0c1c8901f1295090602e814900fe00a40e990f901930d1c06486631ce503261a3833f17b222ac15c87db1df609043cb80c910d10ae61a3833f095613e445587db1ce63bec04984af1a4e037c77685fe83b7396c2a583ac83a700a402e807f02920d5c47b878b06fa19e40bb87e903a629e40ed915b1f32379c8de41db946e284c3bc91ae83a700a4841833f00ba052403f83570f1623dc0bb867925b2050c2558581115604343ec8f9b1f3248f479b87a1037a03c484c863104a6035c50a8a210e6227fa06bc86704e900a61b688f71dca00a48ca805d00fe12ac0a484f901ae4ac47908ff90cc60d042c088ab021a1f6c75280930f2e139c69390c716160f0c4f7819911e1035e014919500ba05243dc81d2805300a477240a794d229c2014c05d029201fc0538363059e05dc36486790286035c0ed866506ee1a5c28684f925623fe41be8dd101e200a43ed926709a900a625580930f2e349c23582b9021a45a40b180291cea42620bbc65b0cc628ca053c05d00fe12ac0a492b11e42198c1a080a70b021f4c0868ebb1d4a1c4427391451eb1035e02e807f02920d5c9588ee50e2a1de4331878b036619e48d684e6814f198c1a0926707f1017647b805c81471c8c058405d86da017203dc0a3014e3904278405d85da3b9c03d817701ae0d5c8ca805d09f20df416083d3095212ec8c091bd0526295c1ea850721262f64739818306161a0c3618941128a23441a8813485830d5c1be833f0362050c25f915b02ce3ed40868b1b05de0a2427392b11e42197445587dd05810bb6176807b02ee035c1ab919500ba13e41be833f21262f64739818309660c2c34186c307ce25043ea88ab0af21f4c7ea8ebb248e2512176c35701ae12fc8ad807b25b205dc8ca805d06fa0cfc0588143097e059c092872709f2450c73385f309ce4ac479084b30d06197436187d5115615e43e98fd51d7610249238d5313e50b8e22986470b2e3f62114c0ab102a399c149833c80f708a41a2817701ae0d5c8ca805d09f201ec7738ee507ca066c0ca909317b2407c1f389630966364c3e987db1d76024c62a85130672430c2ef842b0a0e0dc41e484910cfd01ee1a292d91dca0f940cd819521262f648e183e7100212cc36186831b2621943e987db0af23aec0498fd50442257403d80851aa6399c19c85f306e108a61ab80d70286) (ReplayFast.packedGroup 6 0x37c6938b39096a2d1c0b289a082f70d1c59d805317a239247ec851d0a3e03042a8814b20de3b9c19f817b167a49643ed80931dda2cd41428e97010a248a0bdc00f068e2cec0298bd11c923f6428e851f018200f40a5906f001a0cfc21c8979199641b40148e67052e0cf426d86c10db21f6c04980df1a4e12a41e4807e8183003c1a3800d0dea15840a240538036030402940c5944e01f484d405380a6006c1a3814b20de1764062837b03aa34c41a3906f050602c40bd80211de60d0c7cc8081021a3a4404c895118de10ac0c0825113d50d0e1a38bcf140107562ec801b068e052c029834720de03141bd80b102f6008477983370f7607540b1810d1d2202644a8842b04a227ac0c0822f18f109461a3833f1706132c39941d5816202041a381d503fe28020eac34703fe2f3a0bdc34720de3b640bd8c3717d23a1a0bdc347021f09f44a340c5868e352c1178dad19de027466a80b301622fa47cd831f063231848488dfd02b20b7c05d899281830d1c0bd405380360d1c0a585d900a502561a38b4c80a722b4179837b0f5a0d1c83788ad17d2332c0588cef050a0a0c13d805301763fcc1a38f991e822f82029caf512322c047a0843914fe376c0c08c7c8037176400d8053066e22b2029c01b1de6043c2ec834701620cdc12881d51a962ecc5da837b0f76014c65f8d0d05420b7c3b6909919863a4417280990d961b246378d110e2206046a2866d131208347658a8080a71764128801b03aa02c419b8cfd021e352c1bd87bb048a2ed45d980ed12f23bcc0a8834706460d0c84c82b70eda330c7488585097e025404c847518de34ec0c080bb052e147c293865101821c4435d83ad188a3884105804700a5030607686dd0e160d543cc87750ee21c943a980c501820a1c21980471a8203fc622434392f20d1c65d82e506733a94783867885cb0b942c241d5866e25e41a3911d056a32fc0ea916c84a3006c19b89790bb20d1c05d8251223a0ad465f8cbb22d9094600d85d9066e043c5eb837b0f7602ec13b82ff05f6006c058833701da25e42ec8347001a0b7c65f832319760a5c84c851f0a4e194415b876d19863a4425f80950132094404083ad0d762a32128c00f097e00ec0a8816b15ce11d41198c69187633dc023818104a200ac029c0c100a6018a19bccef17d2058a13bc9ab0b9a172c5aa401b8bb20cdc17b831f00360d1c76c8be90672327c13b8c3086730a7c686827718790cde2ec801b068e25e476c876d06270a7c15b8cbf2132075605d8cba803717641a388ad05ee34746fd8ed917d2006a087c5d90dea043c19b8ea704ca106417d81d5062622b20eacef3066e3a9c0ea8418866f0cdc77981c8866f1bfc0cd9252862706cc68e8dfb19de1f02087c6f5021e0bce18c8384821f0bcc12a86f5068e0034058810f061b420c98580ae821f176437f83471db21db4087925285ef0c7c0e842f39d4e0bb620c807d03a907260e486fe84cb3a4c13241dd83ba069a172c4770a1109de0ad8dfa84cb3a9c132425b8eda426415b88ac84230adc84c41e3973e08cc5da41d199de24a20e2cd091a860a8468c419f9db20a9a0aac07d032a2b5a00fc0352459006e6498155187d00360e8800f0a62007c0e2819f001a006c291853506f6078c0d681a9035e1c3438585d70cee22b465f87bb21320b7c150889483a3003c298801f038a067c006801b0a4614d41bd81e3035a06a40d78211115a32fc3dd82df03a108460078531003e07140cf800d0036148c29a837b03c606a40d585d70c721c3c10e885910fe20a44418877110205bc43c41d1906a01f40ca885a833f067c1c281d1038a06a400f800d003606ac0d7821d06b602b433d812b072e21c42cf821083a309dc1ac827703a2096c27281ab035a09bc0d481af036622740fa877b197e06b40d481ab0f760b9484b8ce684ef096c13c882d00fa0654429425b905201f40ca884e83a3096c0e88357114107460e8825b035206ac13b88790e7e1bec1ae88a284ef0d5c12d41d184b60d5c0d481ab043a14c429182770b3e175c0e8425b835206ac12d92d911420bb45978277914214d4291867704ee227a176c1ad035206ac43c8279110a09bc27285f911461bec44e81f284ef06b40d4865d0e0636cc1178d4c84b714c429185d725b207460d681a9114207444d585cb1d29084642487050df61c0c4608ea7117507464d58705114107160cf85350a6206b40d48523035e32542eb81c50e1e41a414d41c5835a06a464a85230a62176c20382350a2232a20cfc83100fa0e8a0a5ca3100fa2abc0ca8a3081cb136c82440e3801e06b47f740bf835602bc0f24015802a01b400e8162815f3e64040801d002e3fcc0f6851b24c1008651a81d100fa2aca00ec00f0022001a00bc21f24c6086a007c0af002e02fc1c5800f0a5e008400e8521214602b48a185070892191421085d70c620e1c1a386a4815f052410880af01c6172c42140e38a5e007429b80e3002e02bc07285210bae067c3888277045a14cc33a800f029636ac84c8231038a0d1c6fa414b81c614bc29b8017015e039429085d7033e1c4413b87f704f6052a0cfc533002e148433a852f003a386444b83470706096a0a5c017116a22f2071c0af02920bca057c1490a66148429b814b015e17c43869198815f02bc17680e30fe205f40cf40af801e))) (q (q (ReplayFast.packedGroup 6 0x102c2008407081a091c1bd80071eda1eac2eb853b012a46c40178ee11c52039c24a86c921c500be00483f7068e069c017822f022a00c46bd8d77105e0322018c22f03fe00c46598cb7105e0752018c031056607540d080611b4d04560188347196235d46d082bf022900be00483f7068e09146a18c9b005e3462122c00907ee0d1c14382450c5232746a3802f805e0adc08ac46902ae2e4c08a42458296091464e82b71a8d0a1e6908c83192509161e1814b041a0a246508c8f192e2d0c07c8245050d0a2601782b7072a34d467f877f01f209143ac41a7834e34e464c8d3d1a2e34dc31482b70295069e1178d73195e366c6cc82b3019318a40a54095800e175c3d58f6d068e4144004840b0802101c206824706f60fdc72d8025012a138427786c90e221a743e4908d179a04bc48e810520661e2c97584c503d61aec0b5820309422274211826f1c7e069c144822f01923632144ccf51a5e34cc6708c6d0b62187c20940c9845e00c46c78d9108c2365204ac00f004a00ec0038f6d068e00242058401081a091c1bd8095001a039c0648e8d1cea007473340078b6a0d1c828800908161004206824706f60254073800701920a2422f8001004a01fc11785828513003c2da80090802103407385b30816101c1a3800d05d2388c1908175051200ec2668e8c8513003c1a390510012103400692ad054e052c13d828504ca09d41388057102a1c4c4764265868e052450a40c9868e123c24f850d09c61afc19e807f1bce059c77290f702920322003c5b50a3a0024205840d048e0dec72d8e37068e0aec834925f250e001c271833d01760b2a123c0951c6e00241a38247057641a47b6925f097a16e4526910904ed091e04a8009068e081c12384070512052c132877b0f5616e46d1861f1b610a262e287f906420c8c18f802517d639d2132c0090816101c1238207012a0fdc72d83470296382414485b904ca175a144cd7d1a0236746d181d51b510996004840b0802103419283270886484403f82650eca106c2788f090a1a182a123c009012a081c205840d048e009413286bf091e09de30d838484cb00940048347001a4234097891d21060e141ac861b079602bc8758af8848f4ab403f822f1a9a34fc2348ca2840f0d1c82841d58a9200c410383c30c0614fa0c2c34700fe05dc3c441158efa0e6206fc507115241a42414007801e00ec283800d14da3a347118006812b037c71b8347012a497c25e80090a0e0f2415d86f51b9a175c2dc85b50b6604541c2835906ae0c6c30d8b131e1243ac5c580fb1d0a0952073d0451046061471440958dea037c6e685d70b7216d408a80951cb638dc1a3824701ce375c0ea42478dea037c6e681150dfe0024926814881cf003c2a181c31e221adc0048347001a075424984991cea0c6c0ba80e68267110c35c40e781ce010c733812b02661c9c21a41d59d324a2409741c3891e127435c4165856a0aa46b440df83aa037c0b281b303862bfc37a85b90f564664123827682cb070c57f80df02ca07542dc87ab0dea4664132824705f609de10e8b1083ab070c57f83471c6e41a406f86f52322466474986c906ba106424984a50b66175c2aa80e71c3a12040a440e7868e0cf415384dd02ea1afc09980e7025d070e57f86f50aae175c2d9919882cb0d1c71b90691a42396c00484070816346468b862b16ea11ec5b191db0786346a08ac00f1cb6175c29885b3038500260ea800901820d1c0298037022a397c70f851f02ca37ec05d827706a2003c7798347001a15841c2831906b20d740578aff09ce0bfc3ce4165822a0d1c0a88ed8822b059403f80370012030402985d9017609dc08a8dfb1f3202c208ac11505fa41b43b4416583aa00241a380531dce12040b284951dbe09a60cb8e7f1d8d059624084bf1bf500de5e880528013003c02985d9068e00340b286f504d2355c2ad901925da002400580370c6a0a24007800d06ba4b948dd85ae85133d84929426984d203042ec8289062e0512144d2e702c909a600781650dea014c1a3800d1cbe3cac70f851f0ac20bb20a2c14504d236ec1558de2850f0a1c3ab858884d3051415b829f1b89059606080530bb205941bd826903020d440c08de3068e3b9c6ec8cc708d201fc2408495097e12f471483e684d303042ec81d504d20a2414f8351028909a60ea80c100a61764134835180a601043f08f2b06f60d1c77380b1199641b47b480b319863b64040867b0eee44cc8f684bf12a202fc35d845704ea18243884269868e0d4415b826902890d461a38dc504d33f644bc851f04a302ec14b41d580a606061a38e4882cb37940c0816519a906061a390191cbe386428f82a11b8e05ee05d8e1c82cb0d1c15b8e491c3105166698cbd0542331a06fc34702890306007805317a20d1c7248fd90a3a147c0608551029641bc2ec800d01be379470c85611c2a09ec14286270c521a8458f89251c1e03fc134838481bf003c1a38b3b00a62f447248fd90a3a147c0608551007a052c83781b1001a0dec0bd871101be09ec58e80d9170628aa06fc34702960cfc21c818103aa1e9477680df0fa2349c259899f168a059459b41d58f063ac47dd86d883030d1c0a58439067e06043d2874f0f0608fc1fd822304f61d841f48b21245e2d020bdc37b068e1c2c0bd802083030d1c0a584391dda) (ReplayFast.packedGroup 6 0x4c042a98b8102ca0e94546819503aa2a3a0b2ce07052e41a438786bd0c7605941cb8bce82cb2c0c2888b6681c7381c09380bb1c3a003c25f8127001a047c8aa9227024a2c143d381c9005a07ac9808e6701c60d6477a81db06f6078423b8f6902ca17145e7416596062c3c57e86b70c5e07a411781e502ca35ea0f4c25719d2093463841e5856a0a741178d6c83c3117c90885db0b6616dc5e7809515fa3da45c541db801e0cec71e84db2421038e00784bf0f4e049c00681251cce4c0478c8fc9023e13347038b0506fa4af41c28ae10d3618f431892f912a2135c26c84db0f1e0cf41dd80e3084907560ca8a85150612cc3818c5a8393003c01688291e3228445038a89140a02ec4f384370962280c9808c7314260d3c34382cc82ef05dc0168a0d226e06ce13d89fe82ef05dc0a48185801e05020bbc0ed026e47041d287791dea3252075c23122ed01462919202809713143bb816302d64a2409e87b2805b07bc016837d00961de403c81c10a3a155c2a880511852020e04181f70d6607ec11e8ddc8107020c6b3820d1ab5020e11e8b7680a7003c40a4051809607bc016837d00a20d5c7284051805a44da025c02d06fa012c0f78051192a027495a851d0a4a014c2d3820304ba0d5c0f34053813a06b40f784c50f4e014c10185a9075a3c045b08163034e3a42029c25d03d10146016804b03de396c02880530406079c8768f491e65014e00785d91cb63a243d581db0a9616a4262853102d6114403a80ab027a254401140518096176472d802d06fa0e1c0f7835f06ce1c4426287a703d6080c3d581db0ef614c42dc816b04e602ac028402d805a0dec0f785410096420c779835906ba0724437402d801e07bc2a0802d21a2080c0258385068e003402980150062131404181eb02822dba041c00f098a0d1c0068143052a1a3c3f38dd10ae500c638880bb0d9243bc1b981ea805b012c1c281ef0a82014c01887110b5a1d542618f0108a2020c251802c817f04f440a4031801e0e14358870b03de15041a3804b00a600340a08ef3070a1bd402581ef0a82052403f80bf03660a0c0188a730cc634d205fc347029600842e5802e809702ec02540659066185488a404b801e02fc99a81ef068e0e1c03281a922e201e40e08551090a39444198efd010601b45e08ef30aae147428d855b0e6e44fc38686f50692012c03f845d01fe205432085090c2a0fc424884a30756125c0b38e69021a1b040a488cf05a213e4255839d1d523f144fc40bfa60207940c280bf01323da47488f9a817f003c13c804b03aa09140f781851e3202fc10181e10f7625e46728297044a332c779800d04de03ac0f98d0503e2399c2d5833d0a9a136c84c92f902ed07ce07f824703e507c6007804b048a09e40ea818503de02fc101856b1e3225e467282972026332c779800d1a0a0404733833d173607c426d878f097e3d4a0f0cb05099d02fe665910303d6440405f8b0501fa19020c2c00f009609e40ea8ef3001a07bc22980a90156061408082871112015c88081e11cce082432084651e8e39d419181f0850f114c0c281010156012c13c81d5048a3bcc00680ed03ea098c0f9893d01d6219c7a3813684c7003c0068287028219e20eac35903a9061613c82451de6012c0f7806d0106458405f8203030a09cc0ea8288830b42942b385ab07ae1534435909900fe05241318184851307bc122806d0106458405f845304f23bcc02582030512133c2d586430a9a0a1a144c27903de0914036808322c202fc1018ef300963f0c1c28287801e003431c8141213205dc3dd40bf817e440c1ac827482ef05240bb427983de1de2122c24503c909963ad8a3684c7226432f8663032a29da123c63f01fe07d20f2c1ef0ef20792122cef3001a012c0f78319063e1de4980801503e2003c0a0833683ff00ec0b141f18cf2052445981f1030a05dc43141f183de365c88081f082ef01fc44c818516f605dc1a78a4483cb0e1c032837c80a304f4433404b8e1e07bc6df8559098a1e9c2c681eb04061674792804b0776113c0f2404b8e1e0e141ae8ef303de13142c68dbf0ab23c9402580210fea1bec5c4404b83de1c3c6df8559098a1e9c2c681eb0406167445c80ed0366080c5cd83170632012c66e8cdf05420a7c1058ceb191a30e4325878e8097080c0f787b103ee22b4678866f00a2458468f8ce3009631aa0f2c51119c507560f7806506ae21bc1ae80eb84f22caa032c3570e1e019404181d50a4614ac0d58ad880cb1c3c1bd8065192a027495a852501d618fc101825d03cd03ae95a85c30b7e0404320826322d63bcc225807501d5019631c863d0406019408041d5810601b4387837b01fe075400c81e5192a4ad42df924883cb18e4101835903c90756007806d1dfa205404e8c950c722c1462741a78946125479d41a19c3a171208ac1ff041630e2064c0a7174a30041548bec814f029c4808bb6814f0a7415a8bf4812b30145dd829d17f101868fe86f8806329d44fb80a71cad00be03f8149068e052c3c484fd005e03b44308ef3256100be1a3833f11da28dc0539259144e1f4c1fa8ebb04ca3d5c7a0875a800f091c1bd8009068e10342009051000e16e41929117064e3db43d580e7088600bc35d87110a1a3ee42788261040608740129169089900be24c849d1ce9001e1a390510012)) (q (ReplayFast.packedGroup 6 0x1a0c4a48a45006e289a030c48b0053008401480af002e00bc05d807500da09b40ca834502920d1c03090e5084d018600b87ff09f61bf43418657025211ec4b180611df602fc1b88a410dc902fe00784530a0e117c90e40af801e005c010802f0dfa12cc01480bb00ea01b4341894912ae1fec4a086c309f20d3c166842b015e195c094865b00fe117c283847b1296203c218921d129d02be37e8017017625244a08e650fc63ac41a784f9116208f4455407580ea0fbc4a04075896609b4396861280db412c4af402980da005c5f0800f004201e427c8017005e1bf4341869d032e02bc182819b104a00a43888efb0b96044417889ef00fe11ec038845f0a0e19cc6028e80805300840178079032e02bc0cd80170dfa185c03a807f0052435405f87a11c4a12dc40340bf868e00bc3f29146805312cc37e933506923d6401487e4815f02ec0cd89ec80f3005c766406d805e005c766806b8d0600de361806c805f00bc53d80171e0900be00b802f10262f62017c197033600bc24589fc805f003c00b80bb0e0612cc006802f13fa291c51b920f06b61e6c3e680cd14ce024c786402f80fa42ba010c02102aa297a010c06b006e01ac01786830d8601b40cb8079033629644f8807500fe003c05d86f7097201f43628a3b143204e429e834d1bfe00845034079945601f455440758cb6117427c86f7097203b416e81c70fa2403c86381b50856044c0ab8153119211f417884110b9e0cd2036c34105cd01ae00b894d00fa06544b2402f8c2e1a74388802e806f066c52e402f8c2e00241c3402d89fa1d7a010c0210fc900a609c80218ec61cbc3d0830502b9005e017887d0052005498080810eee4c7c7cc80bb006e005c89b8359070a00844a8810122ca3a44135825f00d900860078029005e0d641c280810eee005498f9301005a00dc0918021017621f442e8f9908aa18dc31f8453044201040358149023e035c11384cc80d713e413288c2806f1214017c029006e0df41a4802f0dea005498080810eee4c7c7cc810d10ba3bcc1ab80af00f201ac08e807f0292020427a84ab017e29dc53d8a23203a01d4215844f1d7a17a45324075801e25440808023019601d45328a4114a502fe25584f508ba02fc51089f9148629e47e28dff0d861a1c3f181350b1611b41c883bf203e294205fc00f09ea40a47a8865b049500de014808110ba0d1c05d80ae805f00a4040885d070e0e141a38357015d0056007802d0052020442e8015098a38bc393813d005e44dc40a80c0805f003c01480811c5e04f426287271e921ddc42e8f99015e19247f983470372399c01182c72032497421f822b06750056014808110ba47041a3830d005247041a380150cf600b406080810eee21747cc837b0e223ee401b81cb005d00de1bd8029068e005401680c101021ddc42e8f99028603c4017402d81760a64014808110ba02bc0168f9906b20e1401b80bf00763a444bc89510c6e035a05fc2990052020442e80af006e0d641c29137005a3e743bb931f10fa3e6400b845302024594135806d8c821e1c1314037805200b40408f990532005c113825f1e523a42016c00f053200a400a80811f32005c3bb885d005a00241ac8385005e0c9c13086f3102a1c44018c13d1c5d00be029813d020e042497586210e2100b601480811f320a6400b838706fa0d9c12e871100520a640408777098a06ec01685d9192900b60078029002a020442e80bf1f2900a60078029005a00c4071802f097e059c12a80a100da39ac01b8a05141a284450989e7096210f436181d3217e3afc50140618a0a0182017c14900fe038c0188029005a283450887411426172c27e81d31de6280c4f38d25005e0df2071c359005200b40718037829200a40b38037030a176201bc00f1a5a059c0148177028200da071c1b3141900c61ae8029006201b6004837c8063105c38586f5005200b477991c106ba0cfc1a3800d002a00c4332818500fe13ac0a4871f0686283450882ff16d100a6980802d02ca072403f813f01da01b4071834906fa4af419f8b0f09d600a409b8cad14020bfc50140e380da1de409f802d02ca0724361807f01c613ac38788b9257a0cfc18b8149140231cc3ca810d072d038e03f86f71eb205241578a0080db003c0168165039205c409f807f01c601e499a8dbf069213ac754810d02c601b40549314839305245094171801a36fc0b8416582ca059e0d781a9001a049c16a4165801e0504071413f805a059450840e381c600b478c807f027e4af499a91a5161e05242e4416580fa436a09fc34901c600b4779930106ae04fc1a381491422281c4f38c731426280c500850106d504fe071807f1e3200b41c388b90dea13ac0a483931421038e071837d06ae059a071c00f03be00b40e480e3027e05940068a89179e436c22f930103aa0c6418b837b063a22b465f911d05422f5c84c8b0905ca17445da41d5801e00b40e48f1901c604fc0b2800d1512075486d41df801e00b40e48f1901c604fc0b2800d15122f3c86d8f0702ce076c0ead2bd03aa2a320edc319062e33620b3c00f01c604fc0b2800d151200b40e493011e322f3c86d88b906fa304c0fc8a8c82cb0d1c99a812704b20b5209fc4bf0ef201e409381df0ce60702071c1c91e3212fc01680e31f36058c79b81671e0e3f2409e813f0902) (ReplayFast.packedGroup 6 0x8140bf429381763fcc11083db0b461ad43588ed31ec205244a5424184822f8213ec441087a09f2148c14911e105b60b68c52851302ec204834b1e4215c41a6880484d309a46fd42879c522044089427d92620d14478427983ae09be2e58eea80bf124424a805e817b02c4056840d013626fa05cc0b915be02f4551426d9c0e467a12fc4c50b19096612f825901da067495841ff806607fa0a5c5530816052a12fc25901da3bcc42f425984b2005c12f801704f9097e06284891ce5096612c890500fa23b212cc19511d903a63488e1d01d107ee22a8eb4826f04dc12c41ab8df60b32074c68b01d1019e0fd8066819f033c82c40e38356038a03dc1ad00f505760d5815c82430034090413d893a04f211cc5e703bd08de26d8cc083e700041188233182107162ee8c94831f0b1c805416d98ae08dc6284161995642746bd4107820e2ecc11e8ba8820f08e411d8c1081f72f245e586d1178503de07b823b047a310207bcc4504723172071c09900ae008a06dc0c10675034e22b8208818f00a484940a78c7e3452050c0a10e1e2b82050c3470a0e1c3c33c407b8ace063a015c1f30161007603d802b054e007401a9325014e0a64006812f10aa4a0425e810501420dec3879033259200240da81c70a0e1f2439e80e31ced02861538299003a01ec42a8105005604bc25e80352502029c0068c7516e604e40cf407b802e041a015c01d04d6343c03d8017264a0a9c015837b0b8a1a7c1ad84e68057058400b8299001a0284015865d1dd501ee135801d054e00d46878299001a01ec063909301b202dc81c80db01f5031e14c865d06160c2459986a112fe0bbc10b8d0a80f709ac687932506f6171434f909306d20d845ca82fd018d00ae00b81610142139a00ec26b003a041c15382991a1e30f40e28ba1005632fc677820b014e005c09792810a0e040403d825f01a6086c226402b82da03dc10583f70816341c2a2802b078a0e543c08721125d041e15382991ef202c448d8311013a11ec4358a1b197d007614c9325014e0a9c006826d003a041c0b6c0171db1041e20283fd080e014c65f810702d909b67bc80b112360c44201886a84d70a7415a80a7264a2e8411d822f1b8a35b43028ef484cb099415a829d17ed09965dc82a11745098e60182a9174d098665d82cb25bd0966621820d187d095e854843b085e1f1447a41158f620454652420f886e10bc4d9414b8c9e4a1a09bc20f0e7503560cb81f8818b0d1c12c825700fa05cc1ad8ef30316217c0698a15018a4a4413d814a818b096412b807d068e3bcc42f817306b6062c0698a1501aa28b44a384b51dbe12541b680c5146a003439c87f50d0e0d344b48301059a00a4500842b086628cc09b814a84b305f40ca834704964ac212bc34713d60de41a3824b802e2f82123c5511fb109163668586845306a41ad81b2844b10f42198a4a84130a4c31182b883f33b54404896a83bf02ec4d581f90296077c00a89f71de6254c17e8a7506b620347a0879b143e298c308834d1ba900560be801483f3077c245801513ed077e0ef807d0029077e03e819b03be25aa0fbc3571c9507ce7bc80251236141c71141f186b602fa00ac0151df507a60888f1a83cb13a427184ef01363a340f0cf1702c5075e0eb8015802a06643ef41d783ae01f40efc015083d075e77989f683ab0004118822f1751074e49f8233266237a20e8cdcf0d4237ca0e4c231047a36920e3c715002e11320ddc149170906de3098948836b0a4417d83070c2506ce05580be834f01f4474415b91223de444e8f3d0136057c0c3410f821e069c0ad88ad068e005c0d98157128d069e087897902b60d1c18988ac821f056c0868319063e02740878d0d070a0c7c1538009036e0d1c00b870f237608b47a08ecd21261744010410f83760c64004801702b6069c5f48347021e4b9c0e3870f0369071e6918159188d06ee00b815b17d204341a382f704763d8408741b78e1a46647ce85ed0459063e2df802e82b7005c1a38009031e0c640d380bb063e4af40ad41b5802e02ec18f8319068e03140d98a2b140239cc51a83031e822b8c2e8883a82b70d1c0c78be91db2056c0d98a2b128e28d42e88f6083670d1c13e415b83a2324c618897702b6082c4be41a78012069c179863f17d2086c08080bb0515069e5f4822080eb01ac03a418f9db21db2007c00f0451036e00780da81b3003c06c418d801e06da0c2c00f031d05de00783d082e3003c0eb4167801e1b12050c00f0141059600783ea82bb003c2b94155801e282a0a9c00f19e5050600785ea827f003c517413d801e27d209cc00f143904de0078564826b003c17c4129801e3b6a091c00f0ddd048600784cc823f003c82940cb801e032a038c00f00e1044e0078f5a8223003c57340f1801e0a8a071c00f24b9035e00785ba819b003c36d40c1801e399a05fc00f019902de0079056815f003c3d7406d801e0482030c00f1c7500de0078e3c805f003c29c4023801e008a014c029004201841ad800f002e00bc03e80bb006e003437e8683031a03340368a3512ae29942f78edf1e82411403f8495144602dc28383a10f960d3426381a714a501b600b802f00fa02ec01b806d128e197417f83411e7101b601786c32072005c03e80bb006e1a0c182837d067e3bfc3da8edf00fe195c24a8e2c806f)))) (q (q (ReplayFast.packedGroup 6 0x117c0a481b4825b04c4022845f1f1e06a42328499091a1cdc09681f301e608f45fd8bf10806027460480230c4a05343a285a1042a26ac1708bc2825b04c422f83a8810f021c09640f382621cdc022845f1f1e15740d4846308ca12642468bff17e607cc201809d004605343a285a1042a01ec5e481cd01e504c60fd81d5068e04c401081f283f704c483641d58262125c2468e551fb2154412783e2826306a422f8465092e12340ea803d20a2392472a8fd90aa20f8c1da8087004604c404e800100fe08cc08d41eba2de30443a58c150c3207e20eac1d5080e0d1c228871903e5075624b848d07be2ff41ee41b594ee291418289568197340c5d1801c80f301e4775408f892212ec22b80cb0851022e0478c0b181216da010c5d903f600cc059809b013e02c407f889d17d2005c60d808b0b8e2c140f586f50e1a18e4318870f084a0df40da855720a24284109808504e602ec1ad802109ee00dc72682c7040612a4102820f0a2607543d187a51d761e0c1fd83e902f243d453389f31cca28f2107d0a90336083a102c249040a10bc21b8b22840b37c46f58dcb0d42424a101c08b03f62fa460d81b50aae2c1401980b3013607ac31880b1113a4284109827306fa1c34387905101fe027c212808519960eec1ad8037004224b400b81d90a12052412b808f1ac22e120fdc08b070e06d42ec80b1007a02cc31e895083ef125c0cf41f580fe077c69381490f5208e43de41eb81160e1a0dac08b18362c1470381eb0b723bd4017803b0aa606d20f5c08b070e122402841dd86ba0cca0eac2311961045624c849d033d02d6175913a811f023c2db823117b5023e118800081170d1c82880c50162005c76c808b063e206c153408b868e02c400b8ed9001225e47039051018a022c04782b10709023e00489791c0e02c40458347002e3b646658b0520a2031415d80b52376154c92f85b50b6612f40fd8a1b250e135c26e81d5067a0d6c1ab8359029e02948e681c7022a00cc04741d59c0e02c40048979011605fe18b838482ef08bc65b408b868e414400680c500a20dec387836d017e41a414b8ba080e310ac045811f07e202a45ae4051801e055c028870d0e1e05dc0388b051f860fdc206840b024e031e0638ee4824f049c41e4177801e0144387870d02ae154c0a381d5175619e433a826d0c9a10340678e8d11b501c60a3800f00a21c3c386815703aa2eac0bb81b70cd607740bf83f7026a00a4038417f801e055c028870f028e2eac0ea8177036e07742a985db0b6e13cc00b86570b8e424c0bf8ecd11620d24946417f80a21c345ec4021802e00840bf41dd816219ac6b78134836f154c8348fc11cea381a0bbc147001e07545d584dd09de05dc74680b1081620f4772417782ee003c0ab80510e1e154c2ed91bb013618e40598ccb006608840fb81eb03ea071a0bfc82115a505de00b80510e1e1c340bf407190da06544224051801e055c2a9814703aa2eac02885d91cb6067c0bb81b70d6238ac03888b6836f051c0078177002e1764203823519f618a477d4177828e003c0ab85d9080e08d47b685b51cb605dc0ea8bab1d1a06dc10188b70aea38ac0ee4203801e051c0ab8f6d0b6a07545d581771d1a06dc2ec8407046a1ac40eeccfb0c5218b20dbc5d9080e08d42058177107a22dc0eb86b10c5233ea0cfc177137d055e007819f028e02c4205840d03aa2eac0ab82db05ae3a34196837c82af02c412c8157054a21ac6e941b585b60a9412c419f82ba051c0ea8bab001e067c16b81b70c7206d4582835906ae4a540f38203038d06de0ae819f05ae051c0ea8bab001e17640dac32d065639d20cfc14706f905fe1fb80c682bb05741254177881a17620aec147002e055e14c829b1cde0a920a3c157002e051c00780070e1e1c340628347212600a41fb8e07033e25e41284157828e003c003870f0c620dec0628ee51dd6139c0ff865d1f7a094c13a8408828f003c003870f0e1a0dec1a3855320d602845708fc1067a033c0f28ee4819f0fdc029c017018d003e00780530037143464a8347123a1b24772802b0035014e0078c95115a0dec3dd80c5068e1bd47728eeb03fe3ef414482750bbe02ec79084f90d86014c067819d120e1a1c17f86df09ce1f8c387926f03ad033e3618ee50dea39f44f684e70d0e1c3c0eb86df1d5649aa029c34f061d006e4568c95018a0d1c3b682b7053e426465f83391975003e64a88ad002e0314007844d017606d2007cc950dea22b4007801b002e043c1fb802921261c3c0ef80ab068e00341bd80cf00a60304232814702ae1db4084812f020a0cf43e484bd0a0e13843658061027a0574253856f04e1051e05d801707ee00a48498347067e3b345ec85cb09f249643ed80931dda051c4a08963073605220a3c4f9032a215a00dc017018a1c2c849830906160bfc0e38147036d003e00b8c95115a0d1c006837b018a05fc386870b0036424c36483090616071c0ee800f08f601c404291bb02ee18820eecc95018a0d1c33c8ffb2131003e055845f0a0e05940078fb906de124c34a8ac52529003e83a8221180e01bc007417f992a05fc01483f7021d05fe00b8c95115a0dec3dd9093002e03141a386f50e1e006c0ef80bb1d9a2f640da85cb09f21b0c92d81dd0fa61f6c75d80931dda0a4c042817f0336065c17e89ec82ff) (q (ReplayFast.packedGroup 6 0x3b9c00c810d0dea042c03e815d1dce3b6405183f70e7a00a44b6410b803201040d8837b068e1434364870d0056005c940862104463b3426880e7867e172c11f8751017f1c3438580c50dea0f9c90080a080fb031419f807f0de2052425592050d8627f200cc019009f01f40038009000603141a380790142172c0278181028a0c7c19183211dce172c01e839f00fe198c08d81651c26140c3148e0c809f031402791b88143075c77d407d800e00241bd8347001a02fc16781df00fa06cc142807680331c3c0508019017f0dec7798347001a000c0628edf208a125405f804f01320a9c8dc8113113a19e411d8221026e2144405810f034d02fe8228347001a00f405f8fbc80330284387870d018a05640c08019028a039c0a04019868e3f6428f80bb052e00644bc83f7021505965f382331855056605081578e1e1c340a3831f018a46e4073c09d00f2174408540a18e1e1c340628347004218f41fb820701ce02848f482bb20d62d9c07c815700a6007a0abc50f00fa01dc0ab8f410255039e103802106f6031415380e70113081c06282a70112056477240899de602220acc70d0e1e033c01040e7881a100419180e681a715bc1db80d2829b03141a38ea504c246e20a0c233160d03261a38de725f239ba00ec0c5068e00ac12d4003803a0d1c0a680031fb2013e18f8321018a0d1c0a388ad1de640cc7628e6f197608443b64003868e0dec06486b10cf200740a680031a22149c326818102ae14b47f38159013a192c006814108ee11cc6778f7907ee014c2868f9d0eaa05c4027821a82830d1c1bd80c90d6219e400e814d1a22149c326818102ae14b47f3815900f2027406291b902821744386810a82b3003477990331dbe0a1c0b38e6d092a2144058415786f6157c0a34141801215d42d2410b80a60784772404f8256089c1928347001a00d402782870046041408584a71dca0f3c0878165077503260a6801d068e3f64007c0c5068e0a9c0078ef3206639b2007c0c501960a9c064837b0282003a0a6c639000d05061928327068e00340628cef174202741fb80ad002e04bc283812b07fe1cf435f9093092600a432a82bd1f71032e1328172803b03141a385510a9a00741bd836d02ae0c7c15391bd19de2e8404e82ad015a005c097401d8a9a152c2a8851f068e0034062814d1c3a05641bd8ba10282032c132801d04d642646a48d35050e01e416f8514828303145d08347001a22b45de814102de0a1c154801700f23bec2e58d1c82e7098c5f741598aa215340a6854f0b2a05620b7c8ad17423a3a0acc3470e1a0564736908d02bb005c43580b082b30064819815719de033c7bc414d8a3e15442a68347018a0a9c14b891d018a0a9c18f8347206605720a0cd210476378a065c2b50542032a098c0c500fe198c32f814914ed04b610481de82570c6418f8325048903ee262878481e706a40d68c9481df163401740e18bc21462043c0210302043a03dcc8518fe11a4632401f803e245a03bc01f11fd01ae0e481d31c25010e85e86bc803f02ec03d801f119601f4367401f80ee01ec04380c5068e0cfc0cb819b11ce23f40b9835b0d8601ac25788fb11ba12f476f90330316128c077812b0086007c92288ab0ba2195c39e88f2803f13e403b819711ce1f4c3ed8ebb012637fc3e880e10856430c00f88f081df01dc03d8087032e03140cd88e706b605cc0c5833f11fa12bc46e806b11f612f41a3800d01de1f4c3ed8ebb012637fc3e888eb01c20364217885111e503be47e86c3067e01dc92288ab0ba2195c92688f2810f23bc40b89070322235203dc07b010e01f403c4087817601ec03e808701de01f4062819502de244a043c07b00fa021c077c195120d021e0588077018a01ec36186a711ba01f41a385071c06021c3658c750cce3eb4044c31f028d021e1a38077018a01ec36186a711ba141c70187c9032a1a1c03e84fb001a1b7404387d30fb63aec0498f571efa15c42ef80891222207c776890d23c62422044c70f04be0502043c6c3018a0d1c19f86dd121e364c0ef86570e1e0684926407b818a0d1c19f80770dba3bcc05d88fd11ce23bc36184f91d6e34943f185cb0ba23ac40ef88f31156195c978866311f623743878507249a31d470181a080ef1b7437d81831271011602281950fdd01163f9807d0fdd00e601c8737026100e6077845f02623e3c0d48463092e12647738347010e07ec01c80891fd204d47618577136a18c4194837e807304c47738347010e07ec0ea849b1c7204b4022845f1f1e15740d4846308ca1234201809d00461d1403b80390b4201ec8e781eb0da22e5c5c381cd02b207e2043c13101de011422f846501e6021c10f40f382623b9c1a381d50932126c07782c705ea406409685a10112473c07d80f30b961b446c089aa81e704c4773834701e503be10a821301dd04b60968347029904b609681b5007304c422f80390aba118c77390190e6e022416485a103f601ec0f5823d01e506d6098845f1f1e1cdc0da871903f505367738130825b0534101812c811304c439b81fb0b260222101c131051a3b9a0a6c12d02620534231855d09321cdc73c85a103f60ca403d8fb923f507ee22f83a903e505360969257058e04c424c849b091a1aec39b8e39029a07565fd845f047a0ea45ff41b5892e123422891d4829b) (ReplayFast.packedGroup 6 0x3fc0388d9e805b0d64830402380060df40008c95007a0114059809f01363da4020801722164434016851b0a3a00e41b2836906c2061c0f384950946129435d8023151a2f5403240458082005c00880030002325411480451dce091c39e8039212501160088507000600040798c95008208a40548017008a00b45fe806f007204fc84940458082011408080110a0e000c00080f3192a00f411480a9002e07cc01681b900a2424c38792e10e7a04fc163805500b2015c10f8591006e1abc1d340518002000c64a804101e608a41be802d008a0404008847b01520fdc0f9869d005200e4028805f1da60b642478003000207cc196832b07fd017e0dc85a50ad615a4163806d08e201548088b2509c60cea028c001000632540088507081e01f407284ed067501160088507000600040798c95008208a40548017080603f4169873d0906424c036805f005a085401cc039058a03ac0e84041802200040018c950162141c020847f1c05010677280010006325401e80f306b601ea008c00306fa0d6c001837d0002004400b8ecd000600e400b807f0cb6424c3878efb04f60d640dd40118006000400881ef0072000c0008ee502a20df41a4807f0dea01e427e865b0cc6196433084e70e161c3c0eb827904f60a1402287ed0d8601046c28dcf0db2069418a87d30ece3aec37186e10ac60382020c34506b223aa01cd241047a08c46d540118006000464a807f00220df4885851b221a00f40de80f3005a0d941b081e7007220cc0208017023a1c1c7de818480833b5c1148802807322740ad90b3002e4832016c003192a44340e3802d0072373c1068df280730724118820d1af100b6001823d0466360c1068d70802300040018c95221a1cdc01e806b06fa00440e280b3002e08a4226820d0ed205841198f448023325401e81bd05b2442c28d910d002202d41ad8083038d008e8c69092800300040108003081a00b40118017012601440d4855703ca00e43878e5b006d00e6016809300a2008c00b8021081a414400081a903ca102c093803d080200e416c919f0c9a07a201cc02d0126014482880230042005c20684e70816049c03f93350692043401c870d00f23aa47904039805a024c028905100460084850840b081a049c00b800303ae00e4020848f093e05ac969808b17fa028c607403980421034011802d0126014482881d70816049c00b8003093600e407a808b01462ff460640a389ce15ec14881990292391a045c02d01260144850802325a60084203840d03ae005c0f2800304fa022c73040938046005c010840d03fe07947de9278804700b4011800300020d6c199402380423b9401680512142155c01e81a90126101c00080031cb639842da80a3006e036c27484e302ea01bc080805501c6016401140a38126028600191c0812700841fb870d0e1e031c044c003091101ee7de80b6808300f42ab80bc805b000c5e940298e1a00a2011ce5d043d0006000800306560df2000c015004201040c7840d255a102c2ab800300fe01ec000802d033e1c34011402d8a1a008a000c00104622c52011c0150042010403d818f081a4ab420390a10aae000c011802d0e1e04540ef8e611cf2022c0a48224804700842038401002a41442ab850b004648e4211863103ed008e068803d035e02641478022805b0054010803d2142000c0168099113a3ef4114837d21be087c31c871080f74144850818f035e445c198818d0e3100b600a8021080e414485081af005a02a4080828f023d00b60168003095900b600a80210082063c20692ad00fe102c01e90a10b8e000c00b8fbd0e321c443188fe500f60df493c816309ce0d2403c8213005a09cc05c87ec80f70224118807a811331dc63d846918c501f628386ec809f000c1be4041a032193c164926d1dce037a00fc5bf07da147427885030a0e19d4358870b0e1e04b200ac00306fa0d6c0d18050801f082c41f4003801e05f40208147003e000c04e800702fa005414181c7043a08847f5888b0411010600f804f008206041a38ee70362007c004800f02fa0dec03a8f790242005c0ba8109025e1cf438880d50c4201e411180e680eb0c44435891a803f007c0c0870f0e1a003c1bd80750112150c020807d0189022603a801f03021c3c386800f02fa0dec0628089007a01f600b817d00f20f9c02983f70ba23da46454075801e1c3403a40778282051200fc00f02fa01dc00f807d1dc9007e00f800f02fa055a03ec00f02fa051c387870d019e33ba03bc00f0e1a01da00fc00f0e1a007c03bc01700eb06540cc8076803f00841fb800f02fa0066387870d018d003e1bd83470032003c81c8ef31cd9003e03e8019021a000c0628347067e051c193801f025e117c007850d0e161c3400480070a0e04ac03c83e72126028405f85cb0fb21d7416181c7043a3f540e58de106160bfc4b0400f80320d1c00f812f00fa051c18f86f500ea0024003871103be1f240078ee50cae031403c84f924021f6c1418093038e3bb41cd8963033627ba03ac0bb003e03143878ecd212601d45ec401f802e028c085870f017601e400f80c5068e0cfc79084e7033a1b0c341865d1cfa1ed2085c0a3002e007c14281de8147005c03e8147064e00641a3850d005501f600c837b068e498428f80a302f601f2051d0391de6229a03ec181068e))) (q (q (ReplayFast.packedGroup 6 0x1ddc00b80c5068e003c00186b71dc60044153859d25663de2008c00325121a24788876f068e3874764400b868e003c00186b71dc64a243448f111e3a005c3b784c5018a004414b8e1d0026002c3fc81691c860952008c34700061adc771868d038603142e282550b2a03141538347001a0184015400f8006003c9908011001e060400cc003018a001c00ac1db0709004600780031f51003e0078689068e1a3c70e868b000603ec00880150d5a000c1a3838506b22d7c94a40158102000c06280dd0d6e077c10c85c5070a0d6449b827f162500463bb800f8006433c2cc8347001a03ec0308fa1000e131435c927f0076003c040807302be010c10b80c105820984008809d013e026448d833d030e31d423b80cd09e202c400d92730a160d643084011801e02047bc400f8006433c2cc8347001a03ec26286b9001e00bc33380312119003e01d8003219e16641a3800d01f6018426286b9103211dc0888e2e800b153406b4001800a003c6e48011001e00140018001013a00cc07f804f185214742df8b81002a2fa400c8365004500661fb80170032149400b8efb041247243588435004d0046001837d06b2000c0008005001e0df40088bfd214e1c64445835b002e19041048efa8023000c1be800f000a000400a809d185200a4011832f0022170429680030066027408385f5003e02ca014c00500060df46148525001e00cc04e836504ba087401686b1015a02cc00b808507ee424c0148e2a805b0014001837d06ca003c00a801185ae0a6c0084027802a0b5c00180ad002e0902008c09d04963c5a007c00500060044007802d001e0044110800306fa0014001800100220274116852d0a4a14740138037001e041c2fa835d06ae086c80981ed1d0a016c0538100804f00dc00b8027001e000c008801504421ac416b829b17c100de0078003002208841be821b06b20d5c2b6889103d900b6449837c804f00140018026801f000c0078005004f004400a809d2586008e7209046801f071c0018001002203dc007823d0402249a008c00306fa0d64001837d000a0d741ad80111852147401e81c1043e009c00b80230e1e18fc0808f6907ee031a011c00306fa00141ae835b002230a428e803d0382087c2bc802700021bd438886b10046040401f842b002e3b3477d906d0b96112439e81f480470d74388835b065e30a42df852d0a4a005c00180f301fa3da47668efb0b9600b409c8022805b308430f8c26804f1c640024011800a000c1be825d221e0854002800306fa097404e8c291c821494197835703da0a2c008848d091e2244080850320d90046002800306fa353c12e835b06ae0a2c614852503da443c39380110a3a3f648368719080a100c22982d31df6008e13d81ba8023000408082090c8218b2002c00306fa0d6c0018001192a00442ad910b03de392414c90190592195c0028579042a2ff4358816300ba424c77280ed004600b401b8027046235aa01bc2311969009e77280ed00061bd40bc8103128202ec259894902761a1435187cd004e05b41708c4c804f009c08c87290e3a018c03483af00922f1c3cf402d9b9e33346e08d6318ba07f4013804925f9008e77286b1212600dc01485d100f1001600180110cae00e400b8005005a010477d870d0e1e033c0114041847a18943118dea805b001401c8017005a114c01bcefb0b963b32016c0110072005c002865700461c3c1344005807200b40018001192a0044724855b22160b2432b803d01e600148e28085008211440598f8f0136008c98883b3006d01060008003192a0044724855b221602141be803d12a2040405990df00ae099c8f180f11e99001601c802d0006000464a80111c920b2401e80f31f4e010400280fd1ed2015c07280da800b00040018c9500224064724855b221600b401c8041042601747d3801701da07bc1be82c9020210ac0228df31b0a33346e08c811bd231740d280270206025c1c483c7008e0012022c07f0956000c7668349068a07741ab895912921a1c0d5404180063e9c00b8c950ab6442c72482c9007a03cc10f806f01fe367c06d806101ca1c5c4bc870f00e2034c77d40398006000464a80111c920b242ad910b007a3ef480c8ee506fa00b47d780391f4e177404f809b016201fc1a4865701e61bd403c84fd046e103c0ee803706761c5c360870f03ae3b24369845b09461f4c2148ebb0bbe1b8c14287ec8073000c64a85dd01363b9472482c90ab603cc00182790e1e1c5c01b402d8006000464a80111c920df42ad910b20320b2432b803d01e619c4335802307ee141c0168fbd1dca20f459687490806044410986e70e2219044998039047a090c2044039992a00f47de8d9f007208c407c8c791aa2093487840399be632046b180f900cd00b600181dd00a5008e03c800306fa0d24058801721260284386802909ee17444588bd88023000c0008c95007a00440208017008a02cc0118ee70622091c39580390112424a011c00306fa0d6c01680030002325401e8045016601045fe89510c7e008c0dc837d013e25e46658017002207cc0798051173a1c440a7850d0dd21bac1e6808f20210146001803f192a12f42d182d303b208da016c02300060df4000804512f2332c0208017002207cc07980390112424c38784bd0e361aec134814f093a1284016821f238a) (ReplayFast.packedGroup 5 0x1e2838347001a000c3e484bd18ea04f435e8019001e0d1c0068003070a40cc1ac831d21d611342cf80cd000e0f2c9394019800631d425e8347001a2dcc09c4015868e003400180c50032005401085d5081610342e980230252007c15382bb250e002c30d852706b60d641ab90eb014a113200fc021081a100400183470646007c19081328047006401085d500560fdc005835b018d005600180150189006e004874d1272006c0a4401f82960082004c009002e03141a3801f0042043c043803d1dce004401480b31db204c42408f5f07cd007e0048017068e007c82880230baa174c0178347004e006c097402f8046007c2ea802b001202ac1fb802d802e0d1c00681f1018d00ae1a3800d00060d740914023800e007e0118009002e0d1c0628e49045200441f38028801302c40158009068e007c7248ee70bba01d40b1401f8162247401580050012000c0628347005a3de4846809f013612fc2838fb502d6127c32985c5003e008a016c02b0012058a015c009068e24747368ee50056000c06283470ff20e5c1908ec5197500ae4488347001a3f645e8803d048e146c06c80af2605009e00180c5068e008c3fc8397081a052a004c003068e00cc0138e4920a22d7c7738029001217740588075073e04c2004c027068e3924828802900062d7c85e80c501fe005c323800904520f9a014c00f000636cc1198e18804f008c010840d0816009c00180c50ff203242e240278042000c06285530576001c2e98027012a09da011c00f00062f5c0118bdc804f0d1c835801b24e1008e001899a803f0d1c15d81b680370d1c006800318ea12f4077401180060d1c12386b6801f0c64005c0030709001600184c5001e00143478f2702860b042b692c0800b002c1a38261002e00140088163068e374a002c3470016003c0df8011098a000c002858d001a199c336802f00c2004c0b1845f08ee031400d822b1ef1006e65f88ad1d1a0a740f14013826a0082008c011111e0012008c4c5000a003c00880130b3a00cc7df401380064bda008c4c5000600142c6800f21da0d1c008859d0b1e3bcc38a4011868e00d47ee815f098a000c002858d001e43b40058b19011a01347aa80110122163c38a401197361c52002c011098a1ddc0b5849f0006433c0e7870702c60d1c00580070012003402581ff1f7a02b4015809f0c9a018400280e509821d0a008cea7001e00240038ef3068e002c58c81df0022002c0078347001a000c019891d11223c5c060808d013e4234336847725ae04f48474011801609bc0a6400b801e000c0628347002e3c7435b8ee3001600442e28013050224da009c0032512)) (q (ReplayFast.packedGroup 3 0x31400b8015115a335c84c8323056a078c00e4015800e001400980090baa00ac49e8017000a003c06283470816247420692f900fe04c4846811702ee3282005c51f000e001400980170a5a00ac00d8009127a3bcc0c985bc800f0d1c00a803b004a39b40978ed92502247408283f7000e004c005851f005600b2009c0090006105c57f400b802a0d1c737812f1db239b448e802500764a0408280070032000c22980130186186c0054013868e005476c8e6d123a114c737812f004a00ec9408105000e0064283800f001a000c062801302aa40f466b40198a0e00241a3800d018a143426f80cb15fe3f0c23c845302a5) (ReplayFast.packedGroup 2 0x41c380050302000c00880128007001410380050302003c062800700ee000c0bf4007868e001477380030fc23cac32392fb002e0b8c76c4005800a001c00b80b0800b001c0028009068e003400580150cf2419c0928507002e3bcc0098891018206240078003068e0d748268e9301d2188200ac007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25439 : (runProg 6 (evenMask 217) (s25439,get4 s25439 0) p25439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h48 h70 h78 h88 h92 h93 h96 h112 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4056,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1001 24),(R Z5075 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u70 Z1979 70),(R Z6562 u92 92),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2829,Z7816,Z2829,Z2829⟩⟩,⟨⟨Z184,(R Z4306 u126 126),Z184,Z184⟩,⟨(R u24 (R u22 Z1213 22) 24),Z5196,(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z2205,Z7141,Z2205,Z2205⟩,Z2999⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4768,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1421,Z5344,Z1421,Z1421⟩,⟨(R u45 Z2337 45),Z7422,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3275⟩,⟨⟨(R u16 Z732 16),Z4951,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),(R Z5992 u92 92),(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨Z2649,Z7599,Z2649,Z2649⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5112 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2043,Z6660,Z2043,Z2043⟩,Z2852⟩,⟨⟨(R u65 Z231 65),(R Z4506 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1311,(R Z5233 u126 126),Z1311,Z1311⟩,⟨(R u107 Z2238 107),Z7200,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3067⟩,⟨⟨Z495,Z4825,Z495,Z495⟩,⟨(R u93 Z1498 93),(R Z5519 u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),(R Z7451 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4989 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,Z6306,Z1775,Z1775⟩,⟨Z2673,Z7621,Z2673,Z2673⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4168 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R Z5134 u78 78),Z1148,Z1148⟩,⟨(R u48 Z2069 48),Z6784,(R u48 Z2069 48),(R u48 Z2069 48)⟩,(R Z2889 u88 88)⟩,⟨⟨Z321,Z4718,Z321,Z321⟩,⟨Z1332,Z5257,Z1332,Z1332⟩,⟨(R u107 Z2276 107),Z7247,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3105⟩,⟨⟨(R u107 Z547 107),(R Z4904 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u22 Z1537 22),(R Z5636 u126 126),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u49 Z2528 49),Z7475,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3495⟩,⟨⟨(R Z932 u86 86),Z5032,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1843,(R Z6364 u92 92),Z1843,Z1843⟩,⟨(R u113 Z2725 113),Z7701,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3847⟩⟩,⟨⟨⟨Z141,Z4224,Z141,Z141⟩,⟨Z1187,(R Z5172 u78 78),Z1187,Z1187⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6880,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2963⟩,⟨⟨Z346,Z4748,Z346,Z346⟩,⟨Z1362,Z5299,Z1362,Z1362⟩,⟨(R u109 Z2320 109),Z7403,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3234 u47 47)⟩,⟨⟨Z606,Z4925,Z606,Z606⟩,⟨(R u96 Z1604 96),Z5798,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2579 49),Z7533,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3572⟩,⟨⟨Z981,(R Z5054 u126 126),Z981,Z981⟩,⟨Z1886,Z6438,Z1886,Z1886⟩,⟨Z2789,(R Z7763 u92 92),Z2789,Z2789⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4074,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R Z5081 u78 78),Z1005,Z1005⟩,⟨(R u70 Z1987 70),Z6578,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2833,Z7836,Z2833,Z2833⟩⟩,⟨⟨Z188,Z4388,Z188,Z188⟩,⟨Z1254,Z5202,Z1254,Z1254⟩,⟨(R u43 Z2222 43),Z7160,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u65 Z440 65),Z4775,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1428,(R Z5395 u126 126),Z1428,Z1428⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z7438,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3295⟩,⟨⟨(R Z773 u80 80),Z4973,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6118,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2653,Z7603,Z2653,Z2653⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4126 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R Z5118 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2048,Z6694,Z2048,Z2048⟩,(R u24 Z2859 24)⟩,⟨⟨(R u70 Z277 70),Z4608,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1316,Z5239,Z1316,Z1316⟩,⟨Z2242,Z7216,Z2242,Z2242⟩,Z3077⟩,⟨⟨Z505,Z4846,Z505,Z505⟩,⟨(R u93 Z1503 93),Z5583,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2513 113),Z7457,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4996,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z6314,Z1782,Z1782⟩,⟨Z2677,Z7626,Z2677,Z2677⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4182 u78 78) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1152 24),(R Z5157 u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2079,(R Z6796 u92 92),Z2079,Z2079⟩,(R u49 Z2902 49)⟩,⟨⟨Z329,(R Z4732 u126 126),Z329,Z329⟩,⟨Z1342,Z5282,Z1342,Z1342⟩,⟨(R u45 Z2300 45),(R Z7255 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u107 Z556 107),(R Z4909 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,Z5647,Z1572,Z1572⟩,⟨(R u49 Z2532 49),Z7484,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3503⟩,⟨⟨Z941,Z5036,Z941,Z941⟩,⟨Z1856,Z6386,Z1856,Z1856⟩,⟨Z2748,Z7732,Z2748,Z2748⟩,Z3860⟩⟩,⟨⟨⟨Z166,Z4238,Z166,Z166⟩,⟨Z1192,(R Z5179 u78 78),Z1192,Z1192⟩,⟨Z2175,Z7069,Z2175,Z2175⟩,Z2976⟩,⟨⟨Z351,(R Z4752 u78 78),Z351,Z351⟩,⟨Z1385,Z5307,Z1385,Z1385⟩,⟨(R u109 Z2324 109),Z7408,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3244⟩,⟨⟨(R Z615 u92 92),Z4931,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u96 Z1608 96),Z5857,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2603 113),(R Z7578 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3582⟩,⟨⟨Z985,(R Z5059 u78 78),Z985,Z985⟩,⟨(R u45 Z1892 45),Z6446,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2807,Z7778,Z2807,Z2807⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4096,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,(R (R Z5086 u78 78) u126 126),Z1009,Z1009⟩,⟨Z2002,Z6586,Z2002,Z2002⟩,⟨Z2837,Z7843,Z2837,Z2837⟩⟩,⟨⟨Z192,(R Z4416 u126 126),Z192,Z192⟩,⟨(R u93 Z1287 93),Z5207,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2228 107),Z7191,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z472,Z4780,Z472,Z472⟩,⟨Z1437,Z5412,Z1437,Z1437⟩,⟨(R u48 (R u16 Z2455 16) 48),Z7443,(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,(R (R Z3311 u112 112) u126 126)⟩,⟨⟨(R u16 Z778 16),Z4978,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1731,Z6174,Z1731,Z1731⟩,⟨Z2663,Z7607,Z2663,Z2663⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4138 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u22 Z1097 22) 24),(R Z5123 u78 78),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨(R u48 Z2054 48),Z6749,(R u48 Z2054 48),(R u48 Z2054 48)⟩,Z2868⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),(R Z4644 u126 126),(R (R (R u70 Z297 70) u78 78) u86 86),(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨Z1320,Z5244,Z1320,Z1320⟩,⟨(R u48 (R u43 Z2247 43) 48),Z7221,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,Z3089⟩,⟨⟨Z509,(R Z4874 u126 126),Z509,Z509⟩,⟨(R u93 Z1510 93),Z5594,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2517 113),Z7464,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3452⟩,⟨⟨Z883,Z5001,Z883,Z883⟩,⟨(R u107 Z1815 107),Z6332,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2694 49),Z7631,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4192,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1156 24),(R Z5162 u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2088,(R Z6808 u92 92),Z2088,Z2088⟩,(R u113 Z2934 113)⟩,⟨⟨Z333,Z4737,Z333,Z333⟩,⟨Z1352,Z5288,Z1352,Z1352⟩,⟨(R u45 Z2309 45),Z7270,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3176⟩,⟨⟨Z565,(R Z4915 u78 78),Z565,Z565⟩,⟨Z1592,Z5651,Z1592,Z1592⟩,⟨(R u113 Z2552 113),Z7497,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3534⟩,⟨⟨Z960,Z5041,Z960,Z960⟩,⟨Z1875,Z6414,Z1875,Z1875⟩,⟨(R u22 Z2754 22),(R Z7739 u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3868⟩⟩,⟨⟨⟨Z174,(R Z4246 u126 126),Z174,Z174⟩,⟨(R Z1196 u88 88),(R Z5187 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2196,Z7079,Z2196,Z2196⟩,Z2988⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R Z4759 u78 78),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R Z1408 u92 92),Z5311,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2328 109),(R Z7413 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3261⟩,⟨⟨(R u109 Z659 109),Z4936,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1612 93),Z5861,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2614 113),(R Z7588 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3606⟩,⟨⟨(R u24 Z990 24),(R Z5065 u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 Z1931 109),Z6498,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2818,Z7785,Z2818,Z2818⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R Z5107 u78 78),Z1031,Z1031⟩,⟨(R Z2020 u47 47),Z6608,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u24 Z2844 24),Z7851,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4460,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1307,Z5228,Z1307,Z1307⟩,⟨(R u107 Z2233 107),Z7195,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z480,Z4786,Z480,Z480⟩,⟨(R u93 Z1494 93),Z5416,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R Z7447 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4984,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1756,Z6230,Z1756,Z1756⟩,⟨Z2669,Z7612,Z2669,Z2669⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4156 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u22 Z1106 22) 24),(R Z5129 u78 78),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨(R u48 Z2063 48),Z6779,(R u48 Z2063 48),(R u48 Z2063 48)⟩,Z2877⟩,⟨⟨Z308,(R Z4688 u126 126),Z308,Z308⟩,⟨Z1324,Z5252,Z1324,Z1324⟩,⟨(R u43 Z2252 43),(R Z7238 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u43 Z522 43),Z4900,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1516 93),(R Z5623 u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2521 113),Z7469,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3465⟩,⟨⟨Z924,(R Z5027 u126 126),Z924,Z924⟩,⟨(R u107 Z1828 107),Z6344,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2714 113),(R Z7691 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4204,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1164,(R Z5168 u78 78),Z1164,Z1164⟩,⟨(R Z2099 u112 112),(R Z6846 u92 92),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2952⟩,⟨⟨Z340,Z4743,Z340,Z340⟩,⟨(R Z1356 u92 92),Z5292,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2315 109),Z7292,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3182⟩,⟨⟨Z579,(R Z4920 u78 78),Z579,Z579⟩,⟨(R u96 (R u93 Z1600 93) 96),Z5706,(R u96 (R u93 Z1600 93) 96),(R u96 (R u93 Z1600 93) 96)⟩,⟨(R u113 Z2556 113),(R Z7526 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3550⟩,⟨⟨Z970,Z5046,Z970,Z970⟩,⟨Z1880,Z6426,Z1880,Z1880⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7750 u92 92),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,Z3876⟩⟩,⟨⟨⟨Z178,Z4266,Z178,Z178⟩,⟨(R u24 (R u22 Z1202 22) 24),(R Z5191 u78 78),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z2201,Z7103,Z2201,Z2201⟩,(R Z2995 u126 126)⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R Z4764 u78 78),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1412,Z5333,Z1412,Z1412⟩,⟨(R u48 (R u45 Z2332 45) 48),Z7417,(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,Z3266⟩,⟨⟨(R u16 Z683 16),Z4943,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1617,(R Z5871 u126 126),Z1617,Z1617⟩,⟨Z2628,(R Z7593 u92 92),Z2628,Z2628⟩,Z3620⟩,⟨⟨(R u24 Z995 24),(R Z5070 u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1955,Z6532,Z1955,Z1955⟩,⟨Z2822,Z7805,Z2822,Z2822⟩,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4068,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1002 24),(R Z5076 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u70 Z1982 70),(R Z6564 u92 92),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2830,Z7831,Z2830,Z2830⟩⟩,⟨⟨Z185,Z4310,Z185,Z185⟩,⟨(R u24 (R u22 Z1214 22) 24),Z5199,(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z2206,Z7142,Z2206,Z2206⟩,(R u43 Z3005 43)⟩,⟨⟨(R u1 Z414 1),Z4770,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1422,(R Z5350 u126 126),Z1422,Z1422⟩,⟨(R u45 Z2338 45),(R Z7434 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u48 Z3276 48)⟩,⟨⟨(R Z750 u47 47),Z4966,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u96 (R (R Z1675 u80 80) u88 88) 96),Z5994,(R u96 (R (R Z1675 u80 80) u88 88) 96),(R u96 (R (R Z1675 u80 80) u88 88) 96)⟩,⟨Z2650,Z7600,Z2650,Z2650⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4120,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R (R Z5113 u78 78) u126 126),Z1042,Z1042⟩,⟨Z2044,Z6662,Z2044,Z2044⟩,(R u24 Z2853 24)⟩,⟨⟨(R u65 Z232 65),Z4510,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1312,Z5234,Z1312,Z1312⟩,⟨(R u107 Z2239 107),Z7201,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3073⟩,⟨⟨Z499,Z4830,Z499,Z499⟩,⟨(R u93 Z1499 93),Z5552,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),(R Z7452 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3382⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4990,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,Z6308,Z1779,Z1779⟩,⟨Z2674,Z7622,Z2674,Z2674⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4176 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1149 24),(R Z5135 u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2072,Z6788,Z2072,Z2072⟩,(R Z2890 u88 88)⟩,⟨⟨Z323,Z4720,Z323,Z323⟩,⟨Z1333,Z5278,Z1333,Z1333⟩,⟨(R u107 Z2277 107),(R Z7248 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z548 107),(R Z4905 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1538,Z5639,Z1538,Z1538⟩,⟨(R u49 Z2529 49),Z7477,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3496⟩,⟨⟨Z933,Z5033,Z933,Z933⟩,⟨Z1849,Z6366,Z1849,Z1849⟩,⟨(R u113 Z2726 113),Z7703,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩⟩,⟨⟨⟨Z162,Z4228,Z162,Z162⟩,⟨Z1188,(R Z5174 u78 78),Z1188,Z1188⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7040,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2965⟩,⟨⟨Z347,(R Z4749 u126 126),Z347,Z347⟩,⟨Z1365,Z5300,Z1365,Z1365⟩,⟨(R u109 Z2321 109),Z7405,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3235 u47 47)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4928,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u96 Z1605 96),Z5811,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2586 49),Z7535,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3575⟩,⟨⟨Z982,Z5055,Z982,Z982⟩,⟨Z1887,Z6440,Z1887,Z1887⟩,⟨Z2795,(R Z7764 u92 92),Z2795,Z2795⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4076,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1006 24),(R Z5082 u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u70 Z1988 70),Z6580,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2834,Z7837,Z2834,Z2834⟩⟩,⟨⟨Z189,Z4392,Z189,Z189⟩,⟨Z1278,Z5204,Z1278,Z1278⟩,⟨(R (R u43 Z2225 43) u47 47),Z7168,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u107 Z3031 107)⟩,⟨⟨Z455,Z4776,Z455,Z455⟩,⟨Z1429,Z5396,Z1429,Z1429⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7439,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u96 Z3297 96)⟩,⟨⟨(R Z774 u80 80),Z4975,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6120,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2654,Z7604,Z2654,Z2654⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4128 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1088 93),(R Z5119 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2049,Z6696,Z2049,Z2049⟩,(R u24 Z2860 24)⟩,⟨⟨(R u70 Z286 70),(R Z4616 u126 126),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1317,Z5240,Z1317,Z1317⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z7217 u92 92),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,Z3078⟩,⟨⟨(R Z506 u78 78),Z4848,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1504 93),(R Z5584 u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u113 Z2514 113),Z7459,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3418⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4998,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,Z6316,Z1784,Z1784⟩,⟨Z2678,Z7628,Z2678,Z2678⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4184 u78 78) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1153 24),(R Z5158 u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2081,Z6801,Z2081,Z2081⟩,(R u113 Z2921 113)⟩,⟨⟨Z330,(R Z4733 u78 78),Z330,Z330⟩,⟨Z1343,(R Z5283 u126 126),Z1343,Z1343⟩,⟨(R u45 Z2301 45),(R Z7256 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u107 Z557 107),(R Z4912 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1589,(R Z5648 u126 126),Z1589,Z1589⟩,⟨(R u113 Z2549 113),Z7485,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩,⟨⟨Z957,Z5038,Z957,Z957⟩,⟨Z1866,Z6394,Z1866,Z1866⟩,⟨(R u22 Z2749 22),(R Z7735 u92 92),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3861⟩⟩,⟨⟨⟨Z167,Z4240,Z167,Z167⟩,⟨Z1193,(R Z5180 u78 78),Z1193,Z1193⟩,⟨Z2176,(R Z7072 u92 92),Z2176,Z2176⟩,Z2982⟩,⟨⟨Z352,(R Z4754 u78 78),Z352,Z352⟩,⟨Z1397,(R Z5308 u126 126),Z1397,Z1397⟩,⟨(R u109 Z2325 109),Z7409,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3246⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4933,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1609 93),(R Z5858 u126 126),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2604 113),Z7584,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3583⟩,⟨⟨Z986,(R Z5060 u78 78),Z986,Z986⟩,⟨(R u109 Z1918 109),Z6448,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2810,Z7782,Z2810,Z2810⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R Z5087 u78 78),Z1018,Z1018⟩,⟨Z2006,Z6588,Z2006,Z2006⟩,⟨Z2838,Z7844,Z2838,Z2838⟩⟩,⟨⟨Z193,Z4420,Z193,Z193⟩,⟨(R u93 Z1292 93),Z5222,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2229 107),(R Z7192 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z474,Z4781,Z474,Z474⟩,⟨(R Z1438 u32 32),(R Z5413 u126 126),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u48 (R Z2456 u47 47) 48),(R Z7444 u92 92),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,Z3319⟩,⟨⟨(R u16 Z779 16),Z4979,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1742,Z6182,Z1742,Z1742⟩,⟨Z2664,Z7608,Z2664,Z2664⟩,Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4140 u78 78),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 (R u22 Z1099 22) 24),(R Z5124 u78 78),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u48 Z2057 48),Z6751,(R u48 Z2057 48),(R u48 Z2057 48)⟩,Z2871⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),Z4648,(R (R (R u70 Z298 70) u78 78) u86 86),(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨Z1321,(R Z5245 u126 126),Z1321,Z1321⟩,⟨(R u48 (R u43 Z2248 43) 48),Z7222,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,Z3092⟩,⟨⟨(R Z510 u78 78),Z4879,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1513 93),(R Z5596 u126 126),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2518 113),Z7465,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3455⟩,⟨⟨(R u22 Z894 22),Z5022,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u107 Z1818 107),Z6334,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2708 113),Z7632,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4198,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1157 24),(R (R Z5163 u78 78) u126 126),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2091,(R Z6839 u92 92),Z2091,Z2091⟩,(R u113 Z2937 113)⟩,⟨⟨Z334,Z4738,Z334,Z334⟩,⟨Z1353,Z5289,Z1353,Z1353⟩,⟨(R u45 Z2310 45),Z7288,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3179⟩,⟨⟨(R u16 Z566 16),(R Z4917 u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R Z1593 u29 29) u32 32),(R Z5652 u126 126),(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,⟨(R u113 Z2553 113),(R Z7512 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3545⟩,⟨⟨Z967,Z5043,Z967,Z967⟩,⟨Z1876,Z6416,Z1876,Z1876⟩,⟨Z2763,(R Z7744 u92 92),Z2763,Z2763⟩,Z3873⟩⟩,⟨⟨⟨Z175,(R Z4248 u126 126),Z175,Z175⟩,⟨(R Z1197 u88 88),(R (R Z5188 u78 78) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2197,Z7086,Z2197,Z2197⟩,Z2992⟩,⟨⟨(R u24 Z363 24),(R Z4760 u78 78),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1409 u92 92),(R Z5312 u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2329,Z7414,Z2329,Z2329⟩,Z3263⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4938,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1613 93),(R Z5862 u126 126),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2616 113),(R Z7590 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3609⟩,⟨⟨Z991,(R Z5066 u78 78),Z991,Z991⟩,⟨(R u109 Z1936 109),Z6518,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2819,Z7787,Z2819,Z2819⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4112,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5108 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z2021 u47 47),Z6638,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2846,Z7852,Z2846,Z2846⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4464 u126 126),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1308,Z5229,Z1308,Z1308⟩,⟨(R u107 Z2234 107),Z7196,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3047⟩,⟨⟨Z485,Z4787,Z485,Z485⟩,⟨(R u93 Z1495 93),(R Z5417 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),(R Z7448 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩,⟨⟨(R u48 (R u16 Z790 16) 48),Z4985,(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1768,Z6296,Z1768,Z1768⟩,⟨Z2670,Z7613,Z2670,Z2670⟩,Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4160 u78 78),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 (R u22 Z1108 22) 24),(R Z5130 u78 78),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨(R u48 Z2064 48),Z6780,(R u48 Z2064 48),(R u48 Z2064 48)⟩,Z2878⟩,⟨⟨Z309,Z4710,Z309,Z309⟩,⟨Z1325,Z5254,Z1325,Z1325⟩,⟨(R u107 Z2270 107),Z7242,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u43 Z531 43),(R Z4901 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1517 93),(R Z5630 u126 126),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2522,Z7470,Z2522,Z2522⟩,Z3488⟩,⟨⟨Z929,Z5028,Z929,Z929⟩,⟨Z1833,Z6348,Z1833,Z1833⟩,⟨(R u113 Z2718 113),(R Z7693 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4206,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z5169 u78 78),Z1167,Z1167⟩,⟨(R Z2100 u112 112),(R Z6847 u92 92),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2958⟩,⟨⟨Z341,Z4744,Z341,Z341⟩,⟨(R Z1359 u92 92),Z5295,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2316 109),Z7398,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3184⟩,⟨⟨(R u16 Z582 16),Z4921,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u96 (R u93 Z1601 93) 96),(R Z5707 u126 126),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R u113 Z2557 113),(R Z7527 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3553⟩,⟨⟨Z971,Z5051,Z971,Z971⟩,⟨Z1882,Z6428,Z1882,Z1882⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7755 u92 92),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z3878⟩⟩,⟨⟨⟨Z179,Z4280,Z179,Z179⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (R Z5192 u78 78) u126 126),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z2202,Z7105,Z2202,Z2202⟩,Z2996⟩,⟨⟨(R u70 Z380 70),(R Z4765 u78 78),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1415,Z5336,Z1415,Z1415⟩,⟨(R u48 (R u45 Z2333 45) 48),Z7418,(R u48 (R u45 Z2333 45) 48),(R u48 (R u45 Z2333 45) 48)⟩,(R u48 Z3267 48)⟩,⟨⟨(R Z696 u6 6),Z4948,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u96 Z1655 96),(R Z5872 u126 126),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2645,(R Z7595 u92 92),Z2645,Z2645⟩,Z3633⟩,⟨⟨(R u24 Z996 24),(R (R Z5071 u78 78) u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1967 u6 6),(R Z6534 u92 92),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2823,Z7813,Z2823,Z2823⟩,(R Z4050 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4070,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R Z5079 u78 78),Z1003,Z1003⟩,⟨(R u70 Z1984 70),(R Z6568 u92 92),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2831,Z7833,Z2831,Z2831⟩⟩,⟨⟨Z186,Z4374,Z186,Z186⟩,⟨(R u24 (R u22 Z1217 22) 24),Z5200,(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨(R u43 Z2212 43),Z7143,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u65 Z434 65),Z4771,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1423,Z5351,Z1423,Z1423⟩,⟨(R u45 Z2339 45),Z7435,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u48 Z3278 48)⟩,⟨⟨Z761,Z4967,Z761,Z761⟩,⟨(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96),Z6012,(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96)⟩,⟨Z2651,Z7601,Z2651,Z2651⟩,Z3675⟩⟩,⟨⟨⟨Z35,(R Z4122 u78 78),Z35,Z35⟩,⟨(R Z1068 u29 29),(R Z5114 u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2046,Z6690,Z2046,Z2046⟩,(R u24 Z2856 24)⟩,⟨⟨(R u65 Z233 65),Z4592,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1314,Z5235,Z1314,Z1314⟩,⟨(R u107 Z2240 107),(R Z7205 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3074⟩,⟨⟨Z500,Z4835,Z500,Z500⟩,⟨(R u93 Z1500 93),Z5571,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2511 113),Z7455,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3388⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4994,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,(R Z6310 u92 92),Z1780,Z1780⟩,⟨Z2675,Z7623,Z2675,Z2675⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4178 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1150 24),(R (R Z5136 u78 78) u126 126),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2076,Z6789,Z2076,Z2076⟩,(R Z2891 u88 88)⟩,⟨⟨Z324,(R Z4724 u126 126),Z324,Z324⟩,⟨Z1338,Z5279,Z1338,Z1338⟩,⟨(R u107 Z2278 107),(R Z7251 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z551 107),(R Z4907 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u22 Z1539 22),Z5640,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u49 Z2530 49),Z7479,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3498⟩,⟨⟨(R Z934 u86 86),(R Z5034 u126 126),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1850,Z6384,Z1850,Z1850⟩,⟨Z2731,Z7728,Z2731,Z2731⟩,Z3858⟩⟩,⟨⟨⟨Z164,Z4230,Z164,Z164⟩,⟨Z1190,(R (R Z5176 u78 78) u126 126),Z1190,Z1190⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7044,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2970⟩,⟨⟨Z349,Z4750,Z349,Z349⟩,⟨Z1371,(R Z5301 u126 126),Z1371,Z1371⟩,⟨(R u109 Z2322 109),Z7406,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3236 u47 47)⟩,⟨⟨(R Z613 u80 80),Z4929,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 Z1606 96),(R Z5812 u126 126),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2588 49),Z7543,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3579⟩,⟨⟨Z983,(R Z5056 u126 126),Z983,Z983⟩,⟨Z1888,Z6442,Z1888,Z1888⟩,⟨Z2796,(R Z7765 u92 92),Z2796,Z2796⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1007 24),(R Z5084 u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u70 Z1989 70),Z6582,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2835,Z7838,Z2835,Z2835⟩⟩,⟨⟨Z190,Z4408,Z190,Z190⟩,⟨(R u93 Z1281 93),Z5205,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2226 107),Z7188,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z459,Z4777,Z459,Z459⟩,⟨Z1433,Z5399,Z1433,Z1433⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7440,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u96 Z3299 96)⟩,⟨⟨(R Z775 u80 80),Z4976,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6148,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2659,Z7605,Z2659,Z2659⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4134 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1091 u86 86),(R Z5120 u78 78),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2050,Z6708,Z2050,Z2050⟩,Z2861⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),Z4624,(R (R (R u70 Z294 70) u78 78) u86 86),(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨Z1318,Z5241,Z1318,Z1318⟩,⟨(R u43 Z2245 43),Z7218,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3080⟩,⟨⟨(R Z507 u78 78),Z4868,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1505 93),Z5585,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u113 Z2515 113),Z7460,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3420⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4999,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),Z6322,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2679,Z7629,Z2679,Z2679⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4188 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1154 24),(R Z5159 u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2082,Z6802,Z2082,Z2082⟩,(R u113 Z2924 113)⟩,⟨⟨Z331,Z4734,Z331,Z331⟩,⟨Z1350,Z5284,Z1350,Z1350⟩,⟨(R u45 Z2307 45),Z7261,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u107 Z558 107),(R Z4913 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1590,Z5649,Z1590,Z1590⟩,⟨(R u113 Z2550 113),Z7488,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3524⟩,⟨⟨Z958,Z5039,Z958,Z958⟩,⟨Z1869,Z6406,Z1869,Z1869⟩,⟨(R u22 Z2750 22),(R Z7736 u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3863⟩⟩,⟨⟨⟨Z172,Z4242,Z172,Z172⟩,⟨Z1194,(R (R Z5181 u78 78) u126 126),Z1194,Z1194⟩,⟨Z2177,Z7074,Z2177,Z2177⟩,Z2986⟩,⟨⟨Z353,(R Z4755 u78 78),Z353,Z353⟩,⟨Z1401,Z5309,Z1401,Z1401⟩,⟨(R u109 Z2326 109),Z7410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3258⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4934,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1610 93),Z5859,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2605 113),Z7586,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3585⟩,⟨⟨Z988,(R Z5061 u78 78),Z988,Z988⟩,⟨(R u109 Z1924 109),(R Z6494 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2815,Z7783,Z2815,Z2815⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,(R Z5102 u78 78),Z1019,Z1019⟩,⟨(R Z2017 u47 47),Z6590,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2839,Z7845,Z2839,Z2839⟩⟩,⟨⟨Z194,Z4422,Z194,Z194⟩,⟨(R u93 Z1293 93),Z5223,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2230 107),Z7193,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z475,(R Z4782 u126 126),Z475,Z475⟩,⟨(R Z1439 u32 32),Z5414,(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u49 Z2490 49),(R Z7445 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3326⟩,⟨⟨(R u48 (R u16 Z781 16) 48),Z4982,(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨Z1754,Z6198,Z1754,Z1754⟩,⟨Z2665,Z7609,Z2665,Z2665⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4142 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1100 22),(R (R Z5125 u78 78) u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u48 Z2058 48),Z6755,(R u48 Z2058 48),(R u48 Z2058 48)⟩,Z2872⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),Z4680,(R (R (R u70 Z299 70) u78 78) u86 86),(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨Z1322,Z5246,Z1322,Z1322⟩,⟨(R u48 (R u43 Z2249 43) 48),Z7223,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,Z3095⟩,⟨⟨(R Z511 u78 78),Z4891,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1514 93),Z5617,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2519 113),Z7466,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3458⟩,⟨⟨Z907,Z5025,Z907,Z907⟩,⟨(R u107 Z1819 107),Z6336,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2712 113),(R Z7688 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4200,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1158 24),(R Z5164 u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2094,(R Z6843 u92 92),Z2094,Z2094⟩,Z2942⟩,⟨⟨Z335,Z4739,Z335,Z335⟩,⟨(R Z1354 u92 92),(R Z5290 u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2311 45),Z7289,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3180⟩,⟨⟨(R u16 Z576 16),(R Z4918 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1596 u29 29) u32 32),(R Z5685 u126 126),(R (R Z1596 u29 29) u32 32),(R (R Z1596 u29 29) u32 32)⟩,⟨(R u113 Z2554 113),(R Z7522 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3546⟩,⟨⟨Z968,Z5044,Z968,Z968⟩,⟨Z1877,Z6418,Z1877,Z1877⟩,⟨Z2772,(R Z7745 u92 92),Z2772,Z2772⟩,Z3874⟩⟩,⟨⟨⟨Z176,Z4252,Z176,Z176⟩,⟨(R Z1198 u88 88),(R Z5189 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,Z7098,Z2199,Z2199⟩,(R Z2993 u126 126)⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R Z4761 u78 78),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R Z1410 u92 92),Z5327,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u48 (R u45 Z2330 45) 48),Z7415,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,Z3264⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4939,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1614 93),(R Z5869 u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2617 113),(R Z7591 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3611⟩,⟨⟨Z992,(R Z5067 u78 78),Z992,Z992⟩,⟨Z1939,Z6526,Z1939,Z1939⟩,⟨Z2820,Z7792,Z2820,Z2820⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4114 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5109 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2032,Z6650,Z2032,Z2032⟩,(R u24 Z2847 24)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4484,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1309,Z5231,Z1309,Z1309⟩,⟨(R u107 Z2236 107),Z7197,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3052⟩,⟨⟨Z488,Z4790,Z488,Z488⟩,⟨(R u93 Z1496 93),Z5513,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),(R Z7449 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3355⟩,⟨⟨(R u48 (R u16 Z792 16) 48),Z4987,(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1772,Z6298,Z1772,Z1772⟩,⟨Z2671,Z7617,Z2671,Z2671⟩,Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4164 u78 78),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u24 (R u22 Z1110 22) 24),(R Z5131 u78 78),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨(R u48 Z2066 48),Z6782,(R u48 Z2066 48),(R u48 Z2066 48)⟩,Z2880⟩,⟨⟨Z310,Z4712,Z310,Z310⟩,⟨Z1326,Z5255,Z1326,Z1326⟩,⟨(R u107 Z2271 107),Z7244,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u107 Z542 107),Z4902,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1518 93),Z5631,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2525 49),Z7472,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3489⟩,⟨⟨(R Z930 u86 86),Z5029,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1837,Z6350,Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R Z7695 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4208,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1185,(R (R Z5170 u78 78) u126 126),Z1185,Z1185⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6852,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2959⟩,⟨⟨Z343,Z4745,Z343,Z343⟩,⟨Z1360,(R Z5296 u126 126),Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z7400,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3211⟩,⟨⟨Z589,Z4923,Z589,Z589⟩,⟨(R u96 (R u93 Z1602 93) 96),Z5789,(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R u113 Z2558 113),(R Z7529 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566⟩,⟨⟨Z979,(R Z5052 u126 126),Z979,Z979⟩,⟨Z1884,Z6430,Z1884,Z1884⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7759 u92 92),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,Z3879⟩⟩,⟨⟨⟨Z180,Z4300,Z180,Z180⟩,⟨(R u24 Z1208 24),Z5194,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2203,(R Z7133 u92 92),Z2203,Z2203⟩,(R Z2997 u126 126)⟩,⟨⟨(R u70 Z383 70),(R (R Z4766 u78 78) u126 126),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1416,(R Z5338 u126 126),Z1416,Z1416⟩,⟨(R u45 Z2335 45),Z7419,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u48 Z3270 48)⟩,⟨⟨Z724,Z4949,Z724,Z724⟩,⟨(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96),Z5972,(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96)⟩,⟨Z2646,(R Z7596 u92 92),Z2646,Z2646⟩,Z3637⟩,⟨⟨Z997,(R Z5072 u78 78),Z997,Z997⟩,⟨(R u70 Z1973 70),(R Z6552 u92 92),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2827,Z7814,Z2827,Z2827⟩,(R Z4052 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4072,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R Z5080 u78 78),Z1004,Z1004⟩,⟨(R u70 Z1985 70),Z6574,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2832,Z7834,Z2832,Z2832⟩⟩,⟨⟨Z187,Z4376,Z187,Z187⟩,⟨(R (R u24 Z1226 24) u32 32),Z5201,(R (R u24 Z1226 24) u32 32),(R (R u24 Z1226 24) u32 32)⟩,⟨(R u43 Z2213 43),Z7159,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u65 Z437 65),Z4772,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,Z5362,Z1427,Z1427⟩,⟨(R u109 Z2360 109),Z7437,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u48 Z3281 48)⟩,⟨⟨(R Z772 u80 80),Z4972,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96),Z6014,(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96)⟩,⟨Z2652,Z7602,Z2652,Z2652⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R Z5115 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2047,Z6692,Z2047,Z2047⟩,(R u24 Z2858 24)⟩,⟨⟨(R u65 Z239 65),Z4596,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,Z5238,Z1315,Z1315⟩,⟨(R u107 Z2241 107),Z7213,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3075⟩,⟨⟨Z501,(R Z4836 u126 126),Z501,Z501⟩,⟨(R u93 Z1501 93),(R Z5582 u126 126),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2512 113),Z7456,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3413⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4995,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R Z6312 u92 92),Z1781,Z1781⟩,⟨Z2676,Z7625,Z2676,Z2676⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4180 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1151 24),(R Z5137 u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2078,Z6792,Z2078,Z2078⟩,(R Z2892 u88 88)⟩,⟨⟨Z328,Z4728,Z328,Z328⟩,⟨Z1341,Z5281,Z1341,Z1341⟩,⟨(R u45 Z2299 45),(R Z7253 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z554 107),(R Z4908 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 (R u93 Z1546 93) 96),(R Z5641 u126 126),(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,⟨(R u49 Z2531 49),Z7481,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3500⟩,⟨⟨Z936,Z5035,Z936,Z936⟩,⟨Z1853,Z6385,Z1853,Z1853⟩,⟨Z2734,Z7729,Z2734,Z2734⟩,Z3859⟩⟩,⟨⟨⟨Z165,Z4232,Z165,Z165⟩,⟨Z1191,(R Z5177 u78 78),Z1191,Z1191⟩,⟨Z2155,Z7068,Z2155,Z2155⟩,Z2975⟩,⟨⟨Z350,(R Z4751 u78 78),Z350,Z350⟩,⟨Z1383,Z5302,Z1383,Z1383⟩,⟨(R u109 Z2323 109),Z7407,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3241⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4930,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u96 Z1607 96),Z5819,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2602 113),Z7557,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3581⟩,⟨⟨Z984,(R Z5057 u78 78),Z984,Z984⟩,⟨Z1889,Z6444,Z1889,Z1889⟩,⟨Z2797,(R Z7768 u92 92),Z2797,Z2797⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4092,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1008 24),(R Z5085 u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1990,Z6584,Z1990,Z1990⟩,⟨Z2836,Z7839,Z2836,Z2836⟩⟩,⟨⟨Z191,(R Z4414 u126 126),Z191,Z191⟩,⟨(R u93 Z1286 93),(R Z5206 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2227 107),Z7189,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z471,Z4778,Z471,Z471⟩,⟨(R Z1434 u32 32),Z5402,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7442,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u96 Z3308 96)⟩,⟨⟨Z776,(R Z4977 u126 126),Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6160,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2662,Z7606,Z2662,Z2662⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4136 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u22 Z1096 22) 24),(R Z5121 u78 78),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R u48 Z2051 48),Z6710,(R u48 Z2051 48),(R u48 Z2051 48)⟩,Z2867⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4636,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1319,Z5243,Z1319,Z1319⟩,⟨(R u43 Z2246 43),Z7220,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3083⟩,⟨⟨(R Z508 u78 78),Z4872,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1506 93),(R Z5586 u126 126),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2516 113),Z7462,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5000 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1793 43),Z6328,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2680,Z7630,Z2680,Z2680⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4190,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1155 24),(R Z5161 u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2085,Z6805,Z2085,Z2085⟩,(R u113 Z2928 113)⟩,⟨⟨Z332,Z4735,Z332,Z332⟩,⟨Z1351,Z5286,Z1351,Z1351⟩,⟨(R u45 Z2308 45),Z7263,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3171⟩,⟨⟨Z559,(R Z4914 u78 78),Z559,Z559⟩,⟨Z1591,(R Z5650 u126 126),Z1591,Z1591⟩,⟨(R u113 Z2551 113),Z7492,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3528⟩,⟨⟨Z959,(R Z5040 u126 126),Z959,Z959⟩,⟨Z1873,(R Z6410 u92 92),Z1873,Z1873⟩,⟨(R u22 Z2752 22),(R Z7737 u92 92),(R u22 Z2752 22),(R u22 Z2752 22)⟩,Z3866⟩⟩,⟨⟨⟨Z173,Z4244,Z173,Z173⟩,⟨(R Z1195 u88 88),(R Z5182 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2178,Z7078,Z2178,Z2178⟩,Z2987⟩,⟨⟨(R u16 Z358 16),(R Z4756 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1407 u92 92),(R Z5310 u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2327 109),Z7412,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3260⟩,⟨⟨(R u109 Z657 109),(R Z4935 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1611 93),(R Z5860 u126 126),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2613 113),Z7587,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3586⟩,⟨⟨Z989,(R Z5064 u78 78),Z989,Z989⟩,⟨(R u109 Z1925 109),(R Z6496 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2817,Z7784,Z2817,Z2817⟩,(R Z3979 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4106,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z5106 u78 78),Z1025,Z1025⟩,⟨(R Z2018 u47 47),Z6594,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2840,Z7850,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z206 1),Z4448,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1304,Z5226,Z1304,Z1304⟩,⟨(R u107 Z2232 107),Z7194,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z478,Z4783,Z478,Z478⟩,⟨(R u93 Z1493 93),(R Z5415 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2496 49),(R Z7446 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3337⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4983,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1755,Z6218,Z1755,Z1755⟩,⟨Z2667,Z7610,Z2667,Z2667⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4144 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1104 22),(R Z5126 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u48 Z2060 48),Z6760,(R u48 Z2060 48),(R u48 Z2060 48)⟩,Z2874⟩,⟨⟨Z300,Z4684,Z300,Z300⟩,⟨Z1323,Z5249,Z1323,Z1323⟩,⟨(R u43 Z2250 43),Z7225,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3100 u92 92)⟩,⟨⟨Z512,(R Z4899 u126 126),Z512,Z512⟩,⟨(R u93 Z1515 93),Z5622,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2520 113),Z7468,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3463⟩,⟨⟨Z923,Z5026,Z923,Z923⟩,⟨(R u107 Z1827 107),Z6342,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2713 113),(R Z7689 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4202,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1161,(R Z5166 u78 78),Z1161,Z1161⟩,⟨(R Z2096 u112 112),(R Z6844 u92 92),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2946⟩,⟨⟨Z336,Z4742,Z336,Z336⟩,⟨(R Z1355 u92 92),Z5291,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2313 109),Z7291,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3181⟩,⟨⟨(R u16 Z577 16),(R (R Z4919 u78 78) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u96 (R u93 Z1599 93) 96),(R Z5705 u126 126),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨(R u113 Z2555 113),(R Z7525 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3547⟩,⟨⟨Z969,(R Z5045 u126 126),Z969,Z969⟩,⟨Z1879,Z6422,Z1879,Z1879⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7746 u92 92),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3875⟩⟩,⟨⟨⟨Z177,Z4262,Z177,Z177⟩,⟨(R Z1199 u88 88),(R (R Z5190 u78 78) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2200,Z7100,Z2200,Z2200⟩,(R Z2994 u126 126)⟩,⟨⟨(R u24 Z372 24),(R Z4762 u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1411 u92 92),Z5328,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u48 (R u45 Z2331 45) 48),Z7416,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,Z3265⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4940,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1616,Z5870,Z1616,Z1616⟩,⟨Z2626,(R Z7592 u92 92),Z2626,Z2626⟩,Z3613⟩,⟨⟨(R u24 Z994 24),(R Z5069 u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1943,Z6528,Z1943,Z1943⟩,⟨Z2821,Z7793,Z2821,Z2821⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4116 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5111 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2038,Z6658,Z2038,Z2038⟩,(R u24 Z2850 24)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4502,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1310,Z5232,Z1310,Z1310⟩,⟨(R u107 Z2237 107),Z7198,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3065⟩,⟨⟨Z489,Z4814,Z489,Z489⟩,⟨(R u93 Z1497 93),Z5518,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R Z7450 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z4988,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1774,Z6300,Z1774,Z1774⟩,⟨Z2672,Z7619,Z2672,Z2672⟩,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4166 u78 78),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 (R Z1120 u6 6) 22),(R Z5132 u78 78),(R u22 (R Z1120 u6 6) 22),(R u22 (R Z1120 u6 6) 22)⟩,⟨(R u48 Z2067 48),(R Z6783 u92 92),(R u48 Z2067 48),(R u48 Z2067 48)⟩,Z2883⟩,⟨⟨Z320,(R Z4716 u126 126),Z320,Z320⟩,⟨Z1327,(R Z5256 u126 126),Z1327,Z1327⟩,⟨(R u107 Z2272 107),Z7246,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3104 u92 92)⟩,⟨⟨(R u107 Z545 107),(R Z4903 u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1519,Z5634,Z1519,Z1519⟩,⟨(R u49 Z2526 49),Z7473,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3493⟩,⟨⟨(R Z931 u86 86),Z5030,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1838,Z6352,Z1838,Z1838⟩,⟨(R u113 Z2720 113),(R Z7696 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3830⟩⟩,⟨⟨⟨Z139,Z4220,Z139,Z139⟩,⟨Z1186,(R Z5171 u78 78),Z1186,Z1186⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6867,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2962⟩,⟨⟨Z344,Z4747,Z344,Z344⟩,⟨Z1361,Z5297,Z1361,Z1361⟩,⟨(R u109 Z2319 109),(R Z7401 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3232 u47 47)⟩,⟨⟨Z593,Z4924,Z593,Z593⟩,⟨(R u96 Z1603 96),Z5792,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2576 49),(R Z7530 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3570⟩,⟨⟨Z980,Z5053,Z980,Z980⟩,⟨Z1885,Z6434,Z1885,Z1885⟩,⟨Z2787,(R Z7761 u92 92),Z2787,Z2787⟩,Z3880⟩⟩,⟨⟨⟨Z181,Z4302,Z181,Z181⟩,⟨(R u24 Z1211 24),Z5195,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2204,Z7138,Z2204,Z2204⟩,(R Z2998 u126 126)⟩,⟨⟨(R u70 Z392 70),(R Z4767 u78 78),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1417,Z5339,Z1417,Z1417⟩,⟨(R u45 Z2336 45),Z7421,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u48 Z3272 48)⟩,⟨⟨(R u16 Z729 16),(R Z4950 u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u96 (R (R Z1673 u88 88) u92 92) 96),Z5978,(R u96 (R (R Z1673 u88 88) u92 92) 96),(R u96 (R (R Z1673 u88 88) u92 92) 96)⟩,⟨Z2648,Z7598,Z2648,Z2648⟩,Z3639⟩,⟨⟨(R u24 Z1000 24),(R Z5074 u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u70 Z1976 70),(R Z6554 u92 92),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2828,Z7815,Z2828,Z2828⟩,Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25439 ok25439)
