import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224719085) (lf 1044925284241702948) (lf 57349)) (node (lf 352291) (lf 1080943082922541072) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 113260301500446) (lf 12953575583) (lf 12953575583)) (node (lf 1826971) (lf 936823494854443016) (lf 1826971) (lf 1826971))) (node (node (lf 110511187435657) (lf 3277077) (lf 6789149506826970382372) (lf 110511187435657)) (node (lf 16040468651) (lf 9371954874934276915216) (lf 16040468651) (lf 16040468651)) (node (lf 15503777927) (lf 1080977167783411752) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 140751649669156) (lf 1990851) (lf 1990851))) (node (node (lf 14027202705) (lf 3539279) (lf 1153018272770555942) (lf 14027202705)) (node (lf 3557187621) (lf 139648178307096) (lf 3557187621) (lf 3557187621)) (node (lf 100949364644900102929432590) (lf 112162400469046) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 140751650029648) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094462601) (lf 98966985670684) (lf 1153055656971763762) (lf 101715094462601)) (node (lf 94298575369917379513745432) (lf 13690830876) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 102762974726248130400632900) (lf 8855446067257749012544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347121) (lf 8560226073697495678984) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1335435) (lf 115457101795695841518534718) (lf 855777398426681386) (lf 1335435)) (node (lf 10846928731713944436742) (lf 9664004112) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4362592305) (lf 900818886352863272) (lf 4362592305) (lf 4362592305)) (node (lf 8389369933) (lf 1062972117136277518) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624500363) (lf 3195173) (lf 6567833613938326896676) (lf 13624500363)) (node (lf 855780697633505422) (lf 86871619387416) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 128106595147913) (lf 7600878312461798129716) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 1004407181917274154) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801155093) (lf 3473761) (lf 9002803834970951778346) (lf 46732801155093)) (node (lf 101716973740197) (lf 109955994943516) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434569) (lf 7600923351756606799930) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152652) (lf 7674512142180183867400) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7969822190145161560200) (lf 109962102112296) (lf 1153051260133146692) (lf 7969822190145161560200)) (node (lf 138001528610995) (lf 1135039055815114780) (lf 138001528610995) (lf 138001528610995)) (node (lf 581655) (lf 9298086864632337252424) (lf 581655) (lf 581655)) (node (lf 16577880243) (lf 140748226936846) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1220741) (lf 141304358772929) (lf 140749300826160) (lf 1220741)) (node (lf 57727649128487) (lf 7084387473004291375120) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231053472) (lf 1144014369366392872) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1826975) (lf 122606956314666) (lf 1826975) (lf 1826975))) (node (node (lf 9731956871) (lf 3162419) (lf 9002839860469435924516) (lf 9731956871)) (node (lf 11216124835161333628944) (lf 100065759117336) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5302214667) (lf 112162266251316) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 950367285326413872) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230218758660702340) (lf 3506545) (lf 7010591507102250238000) (lf 7822230218758660702340)) (node (lf 34638441930803) (lf 1135006070465789980) (lf 34638441930803) (lf 34638441930803)) (node (lf 101553901283135817486237712) (lf 9298086856935755857978) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040943823) (lf 7674584199774221926408) (lf 16040943823) (lf 16040943823))) (node (node (lf 10551960982613777399830) (lf 1135007169977540662) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389091381) (lf 7822230222052832739358) (lf 8389091381) (lf 8389091381)) (node (lf 2023575) (lf 139651667968076) (lf 2023575) (lf 2023575)) (node (lf 1135041812513980596) (lf 936836693356052500) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 1062957274937262148) (lf 13356032135)) (node (lf 12550758539) (lf 7822320286348798918672) (lf 12550758539) (lf 12550758539)) (node (lf 117111478853765) (lf 1080969471201902632) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 17181696160) (lf 843877) (lf 843877))) (node (node (lf 1225023080250851336) (lf 3195205) (lf 9003074047650059616292) (lf 1225023080250851336)) (node (lf 133603213615283) (lf 109961363914776) (lf 133603213615283) (lf 133603213615283)) (node (lf 15906480331) (lf 139650057355316) (lf 15906480331) (lf 15906480331)) (node (lf 131957033582820) (lf 1004417078461595704) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12282224791) (lf 3383707) (lf 8781587024572645507120) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 918839882200645660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178579089) (lf 8855337980866691924032) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 6789194527430081380360) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 123705863954585) (lf 16913031292) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823350956091) (lf 102265185058846) (lf 69823350956091) (lf 69823350956091)) (node (lf 761931) (lf 139653010145376) (lf 761931) (lf 761931)) (node (lf 16980599027) (lf 6789203541226405904404) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 548883) (lf 9445872513900345131228) (lf 140748495519780) (lf 548883)) (node (lf 1400995) (lf 6862900443329807499280) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 8855446048566051340318) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056395) (lf 1044957718224109576) (lf 2056395) (lf 2056395))) (node (node (lf 900803497552822404) (lf 3424537) (lf 8707610890496253411364) (lf 900803497552822404)) (node (lf 12819243151) (lf 83565568294936) (lf 12819243151) (lf 12819243151)) (node (lf 57729796874309) (lf 1135023662652096552) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 1004399485067329574) (lf 1876069) (lf 1876069))) (node (node (lf 114910844690577) (lf 3391829) (lf 8560226090190170095654) (lf 114910844690577)) (node (lf 64324987412517) (lf 819741997224149020) (lf 64324987412517) (lf 64324987412517)) (node (lf 113813078204559) (lf 9298086854736732602422) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533805) (lf 1099008065611399276) (lf 8389533805) (lf 8389533805))) (node (node (lf 101715094446217) (lf 1597468) (lf 8560226100085774745656) (lf 101715094446217)) (node (lf 106115288703129) (lf 13825064988) (lf 106115288703129) (lf 106115288703129)) (node (lf 134705007206549) (lf 131954281152576) (lf 134705007206549) (lf 134705007206549)) (node (lf 132506789224625) (lf 1153035862943596552) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 7158066364012550996100) (lf 141304358887615) (lf 1062942981286101034) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 8264952072126085890064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691389089) (lf 1080962874132037672) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305037) (lf 1004392886789505044) (lf 15101305037) (lf 15101305037))) (node (node (lf 112159850840196) (lf 3162407) (lf 7674638258362913259556) (lf 112159850840196)) (node (lf 1071961176731336846) (lf 900803493189976088) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 128106595131529) (lf 7084387492795500675124) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 1044951123436044330) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840614172431630340) (lf 3228003) (lf 1153022671085568042) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 327708) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843434513) (lf 9298023806540972556346) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 792721504474628104) (lf 1957999) (lf 1957999))) (node (node (lf 1946378251) (lf 1597480) (lf 1153049061915164752) (lf 1946378251)) (node (lf 138001260109995) (lf 810734797835272222) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827033) (lf 9298167929425630068808) (lf 1827033) (lf 1827033)) (node (lf 68727329169461) (lf 7231916388498450808846) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221666949) (lf 141303419248833) (lf 1098976176351641650) (lf 13221666949)) (node (lf 31339370061861) (lf 8855274904083629555728) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 927843783054671912) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 122607895838776) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13892722831) (lf 3359031) (lf 1153025969217847332) (lf 13892722831)) (node (lf 132504104607889) (lf 9297996766251510611992) (lf 132504104607889) (lf 132504104607889)) (node (lf 15772278987) (lf 9298086853637220974644) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 1004417077924724784) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080579607) (lf 3228021) (lf 1153022671488221232) (lf 2080579607)) (node (lf 65424767508519) (lf 918834384642424860) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912858316945) (lf 8855446063959214129210) (lf 114912858316945) (lf 114912858316945)) (node (lf 9372026984762366017742) (lf 1153011673687425032) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88521357615247) (lf 13087752250) (lf 88521357615247) (lf 88521357615247)) (node (lf 532533) (lf 6863008537417445982238) (lf 532533) (lf 532533)) (node (lf 5973385289) (lf 9298167932724164952142) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 6272631656766815633428) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 1062963872007028816) (lf 22541666230281)) (node (lf 401451) (lf 9298059812248247402512) (lf 401451) (lf 401451)) (node (lf 8412670172896167502018) (lf 918844280247222312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 950356289404665892) (lf 1892581) (lf 1892581))) (node (node (lf 9731956873) (lf 3342661) (lf 6494019617145101828134) (lf 9731956873)) (node (lf 133602945163411) (lf 9298077831044803428376) (lf 133602945163411) (lf 133602945163411)) (node (lf 15906513101) (lf 8264979114614571089974) (lf 15906513101) (lf 15906513101)) (node (lf 131957033566408) (lf 1071979319209607224) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 31337759285257) (lf 3506559) (lf 8781695110963702595632) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 12885426204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506252353681) (lf 8265060184905422045248) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 8560081958509419560968) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 106113677861009) (lf 7084234350616960499728) (lf 106113677861009) (lf 106113677861009)) (node (lf 34638576148511) (lf 7822284265248361283614) (lf 34638576148511) (lf 34638576148511)) (node (lf 679963) (lf 9372081028500401651824) (lf 679963) (lf 679963)) (node (lf 17114816747) (lf 8781587009179482718228) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1204357) (lf 1139548161054703836) (lf 936839992696242214) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 837748699420753936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866527) (lf 131951999451166) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810525) (lf 1004392886386851854) (lf 1810525) (lf 1810525))) (node (node (lf 2885804043) (lf 3440925) (lf 6567806592340562624548) (lf 2885804043)) (node (lf 11476983951) (lf 900803493189877784) (lf 11476983951) (lf 11476983951)) (node (lf 57729796874249) (lf 1135030259721961512) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 1071979318001647654) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 3473751) (lf 1153055656166457382) (lf 10134659219)) (node (lf 7852204085) (lf 1008893184392282140) (lf 7852204085) (lf 7852204085)) (node (lf 8781650092566125265038) (lf 8855446061760190873654) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 140753461993582) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 119307817394313) (lf 878307491057238046) (lf 1153049060304551992) (lf 119307817394313)) (node (lf 105565532897432) (lf 14227767324) (lf 105565532897432) (lf 105565532897432)) (node (lf 9003002018649834406036) (lf 139650862661696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8892402629997261095088) (lf 1153055654153191432) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4630585349) (lf 9445881521099197104318) (lf 828759099197292592) (lf 4630585349)) (node (lf 127005875298439) (lf 9371756716550672252944) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197744801) (lf 837769590141796392) (lf 141300197744801) (lf 141300197744801)) (node (lf 16980353229) (lf 1062965520469164052) (lf 16980353229) (lf 16980353229))) (node (node (lf 13691388036) (lf 3326247) (lf 9002803831672416895012) (lf 13691388036)) (node (lf 3288670225) (lf 1134990677302902808) (lf 3288670225) (lf 3288670225)) (node (lf 8560262142083443769540) (lf 8265006135112823734324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 1071972721200316458) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117110136283283) (lf 3342697) (lf 1153035865225297962) (lf 117110136283283)) (node (lf 134702591025301) (lf 837768490630152220) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192781) (lf 8855337977568157040698) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 1062937482117349384) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671579275) (lf 13087703092) (lf 1153052360450097232) (lf 10671579275)) (node (lf 1126004372998013082) (lf 918821190502776862) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728711) (lf 113263388508236) (lf 1728711) (lf 1728711)) (node (lf 139104664576213) (lf 1153022669206519822) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2617368583) (lf 9482770506746634698944) (lf 1062950677867495480) (lf 2617368583)) (node (lf 57728185999397) (lf 7379562399781945344016) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 12482723880) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622460577) (lf 122609506451536) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13892706439) (lf 3244351) (lf 1153029267752779812) (lf 13892706439)) (node (lf 92484965266054652776169490) (lf 7600923333064909127704) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 59928820162629) (lf 116560312827956) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129453998121) (lf 1071979318672736304) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3691241495) (lf 3449251) (lf 8781505959779352690736) (lf 3691241495)) (node (lf 101717107957927) (lf 1144014369366392860) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353743) (lf 131953878499386) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 8560036922513145774088) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 105014032031887) (lf 13423370312) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389140509) (lf 8855256897381701435422) (lf 8389140509) (lf 8389140509)) (node (lf 5973286937) (lf 123159530176596) (lf 5973286937) (lf 5973286937)) (node (lf 17114783927) (lf 9002749779680795328532) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 1071984265401319528) (lf 79791760533807327459983364)) (node (lf 892971) (lf 9298077826646756917264) (lf 892971) (lf 892971)) (node (lf 8412670172895966150788) (lf 1080973869248479272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 1004410480049553444) (lf 1876131) (lf 1876131))) (node (node (lf 88520417992841) (lf 3457353) (lf 1153014974235623462) (lf 88520417992841)) (node (lf 8929043885775664726162) (lf 8855392002071987912728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15906611405) (lf 9371783759039157452854) (lf 15906611405) (lf 15906611405)) (node (lf 16040960235) (lf 1062972120357503038) (lf 16040960235) (lf 16040960235))) (node (node (lf 84628054252196339615170568) (lf 878300893047848976) (lf 9003074054247129382960) (lf 84628054252196339615170568)) (node (lf 31339772813337) (lf 1008916274136809500) (lf 31339772813337) (lf 31339772813337)) (node (lf 8855446076609772716176) (lf 7822347334334842257472) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419363561) (lf 7674647250169005228040) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 864779649745617040) (lf 8855121781696298680336) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 11732696719620923932726) (lf 9371810767442782191646) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 104576584825608356753915930) (lf 1004392885984198664) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372081034555501134010) (lf 747687708834709540) (lf 9372081034555501134010) (lf 9372081034555501134010))))) (node (node (node (node (lf 1204359) (lf 14093884496544902529118) (lf 140748629737510) (lf 1204359)) (node (lf 125355399856260) (lf 927820693310341136) (lf 125355399856260) (lf 125355399856260)) (node (lf 17114325151) (lf 9372080983420424912926) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 1004399483456716814) (lf 6510321693) (lf 6510321693))) (node (node (lf 1663115) (lf 3473695) (lf 8560054952304818077732) (lf 1663115)) (node (lf 16040419471) (lf 10200776728) (lf 16040419471) (lf 16040419471)) (node (lf 99135754527527676485861384) (lf 1144046255204073512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 950357389318963242) (lf 7852564517) (lf 7852564517))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7674638261661448142890) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 98959536488476) (lf 3557072917) (lf 3557072917)) (node (lf 53331750412365) (lf 131953610063926) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 720654014831771656) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7969714099905612644488) (lf 100066497314856) (lf 1153051259730493502) (lf 7969714099905612644488)) (node (lf 4228341803) (lf 15033171996) (lf 4228341803) (lf 4228341803)) (node (lf 974937) (lf 112163608428616) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 828750301896310798) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1122437) (lf 141304359002337) (lf 1044931881311469616) (lf 1122437)) (node (lf 22542605918217) (lf 8855256889685120040976) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197630113) (lf 1008906378532012072) (lf 141300197630113) (lf 141300197630113)) (node (lf 778271) (lf 122606553661476) (lf 778271) (lf 778271))) (node (node (lf 9961593097067773902854) (lf 3260715) (lf 9002812838871671652388) (lf 9961593097067773902854)) (node (lf 7583703057) (lf 98966247473176) (lf 7583703057) (lf 7583703057)) (node (lf 8560262142083443769480) (lf 8265042163909842763828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 140752455024682) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283269) (lf 3408241) (lf 1153051258388316202) (lf 117110136283269)) (node (lf 1098979476296319124) (lf 927840484519739420) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53331750363153) (lf 112162668904506) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735759) (lf 6272631650169745866760) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 837756402512576650) (lf 954870335600754742) (lf 1153051262549065832) (lf 837756402512576650)) (node (lf 4362559517) (lf 10603528222) (lf 4362559517) (lf 4362559517)) (node (lf 2023647) (lf 123158993305676) (lf 2023647) (lf 2023647)) (node (lf 139104664461493) (lf 765699907515662356) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 936853186835775550) (lf 13355786375)) (node (lf 57727649128457) (lf 105562780467216) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747322053) (lf 918839882200645672) (lf 117111747322053) (lf 117111747322053)) (node (lf 8302034753247350751392) (lf 130856044986478) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 26939175854089) (lf 3506497) (lf 1153035864822644772) (lf 26939175854089)) (node (lf 102816619602099) (lf 7600959361861928157208) (lf 102816619602099) (lf 102816619602099)) (node (lf 12249124504285802504260) (lf 9371954894725486215220) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13282128667113555558440) (lf 140752455073840) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12282175639) (lf 3391869) (lf 8707746005082144538672) (lf 12282175639)) (node (lf 101717107859607) (lf 12482723868) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 139650460008506) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 7674611221371986198536) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8191210140627843072142) (lf 14228676692) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1024029) (lf 7084387480700872769566) (lf 1024029) (lf 1024029)) (node (lf 15101272265) (lf 138552693194836) (lf 15101272265) (lf 15101272265)) (node (lf 8523849851) (lf 7674638249566820237332) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 110510650499207) (lf 3457297) (lf 140753327358060) (lf 110510650499207)) (node (lf 892965) (lf 116557896908816) (lf 892965) (lf 892965)) (node (lf 15503794375) (lf 1080976068271767592) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 1062965521542905892) (lf 1892515) (lf 1892515))) (node (node (lf 11879456905) (lf 3490125) (lf 7674638259462424887334) (lf 11879456905)) (node (lf 3825639475) (lf 131951596797976) (lf 3825639475) (lf 3825639475)) (node (lf 61028197556239) (lf 105565330604086) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846282987) (lf 1099000917779185732) (lf 16846282987) (lf 16846282987))) (node (node (lf 84122774184073) (lf 1144003925214478352) (lf 8707691962986127622194) (lf 84122774184073)) (node (lf 35737953542185) (lf 1144024264971190300) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990867) (lf 9298086860234290741312) (lf 1990867) (lf 1990867)) (node (lf 141303419347177) (lf 1153022668803866632) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8265006124671624741008) (lf 864770297587531792) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 140200686117051) (lf 8855355976573503766558) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056413) (lf 1004399483054063624) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 828752502127525924) (lf 14020088513050675347548) (lf 14020088513050675347548)))))) (node (node (node (node (node (lf 155653) (lf 141304224719069) (lf 1062939682751217700) (lf 155653)) (node (lf 417827) (lf 9663905808) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 9371873817837565493278) (lf 17114341567) (lf 17114341567)) (node (lf 1728715) (lf 950373879711924232) (lf 1728715) (lf 1728715))) (node (node (lf 684626317392527492) (lf 3293461) (lf 7231871364596804927524) (lf 684626317392527492)) (node (lf 12819243175) (lf 131951059927056) (lf 12819243175) (lf 12819243175)) (node (lf 8486430125394151096454) (lf 1144027563506122792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 140752454975524) (lf 1990819) (lf 1990819))) (node (node (lf 97317584773257) (lf 3244369) (lf 8560118003799113007142) (lf 97317584773257)) (node (lf 3557187605) (lf 9372080980121890029592) (lf 3557187605) (lf 3557187605)) (node (lf 100949364644899552838074382) (lf 9298077847537477845046) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 140752455336016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88520954912905) (lf 107214597963804) (lf 8707718987882426777656) (lf 88520954912905)) (node (lf 106115288719541) (lf 1135019264605519900) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762089264516544363790356) (lf 123158187999296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057660081) (lf 8707800026287440527368) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597579) (lf 141304358985967) (lf 882798996190953514) (lf 1597579)) (node (lf 10847144912192706764834) (lf 1134986279256391696) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4362543153) (lf 918833285130780712) (lf 4362543153) (lf 4362543153)) (node (lf 6241755165) (lf 1071979316391034894) (lf 6241755165) (lf 6241755165))) (node (node (lf 13758505099) (lf 3260709) (lf 6789194542823244169252) (lf 13758505099)) (node (lf 1071961176731369638) (lf 810731499300388888) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 128107132035269) (lf 8264961099116549947444) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 950367284923760682) (lf 15638241445) (lf 15638241445))) (node (node (lf 46731190509573) (lf 3490145) (lf 1153018273038991402) (lf 46731190509573)) (node (lf 101716973740181) (lf 112155286634524) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523123217) (lf 8265006138411358617658) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135039063399416012) (lf 1153002877594271752) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1269787) (lf 123156241842216) (lf 8707908152260916215888) (lf 1269787)) (node (lf 105015911211163) (lf 16912449564) (lf 105015911211163) (lf 105015911211163)) (node (lf 974871) (lf 116561655005256) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 6493992582353198022670) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1351813) (lf 141304224686305) (lf 828760198708920370) (lf 1351813)) (node (lf 31338833174537) (lf 7379535378184181071888) (lf 31338833174537) (lf 31338833174537)) (node (lf 9445602264933327044768) (lf 864793387331960872) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1843297) (lf 96767761342512) (lf 1843297) (lf 1843297))) (node (node (lf 113809185431687) (lf 3195187) (lf 1153022670682914852) (lf 113809185431687)) (node (lf 12953460881) (lf 7084387477402337886232) (lf 12953460881) (lf 12953460881)) (node (lf 13893214411) (lf 9298077846437966217268) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 1004410480854859824) (lf 16577847527) (lf 16577847527))) (node (node (lf 954862087049461892) (lf 3539313) (lf 7674674293757002055728) (lf 954862087049461892)) (node (lf 31339772796967) (lf 1144013269854748700) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 9371873833230728282170) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718439) (lf 8560027915313891016712) (lf 17114718439) (lf 17114718439))) (node (node (lf 10551960982613777399822) (lf 1135014320695902262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 483357) (lf 8264952079822667284510) (lf 483357) (lf 483357)) (node (lf 9076798002143725928598) (lf 116562057658446) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135041812513849524) (lf 1062937482922655764) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 1071964474192019524) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 8265042144118633463824) (lf 15772115115) (lf 15772115115)) (node (lf 125908377247941) (lf 12885426216) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 1004393987374891044) (lf 876647) (lf 876647))) (node (node (lf 1225023082331250702) (lf 3227973) (lf 1153051257985663012) (lf 1225023082331250702)) (node (lf 133602810945683) (lf 9298059816646293913624) (lf 133602810945683) (lf 133602810945683)) (node (lf 130306155323589) (lf 9372080995515052818484) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461640) (lf 1044957721445335096) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12282159239) (lf 3408255) (lf 9002947953457562779696) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 927847081589604380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353737) (lf 109964048269376) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 7010555456314998652936) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 106113677910161) (lf 17047249022) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356211743) (lf 9371783745845017919518) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007709) (lf 9372081019704308629600) (lf 1007709) (lf 1007709)) (node (lf 16980599019) (lf 9002812830075578630164) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153060609606975724) (lf 765703206855852070) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 86871082516496) (lf 1466531) (lf 1466531)) (node (lf 140200551866551) (lf 123155906297886) (lf 140200551866551) (lf 140200551866551)) (node (lf 1663131) (lf 1062965519663857672) (lf 1663131) (lf 1663131))) (node (node (lf 900803498022609030) (lf 3522841) (lf 8781397866791225835556) (lf 900803498022609030)) (node (lf 16040583345) (lf 810731499300290584) (lf 16040583345) (lf 16040583345)) (node (lf 44535120437257) (lf 1144030862041055272) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 1004403883113906214) (lf 7852597349) (lf 7852597349))) (node (node (lf 7674638256168252850312) (lf 3424597) (lf 8707908129171172032550) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 900806791724777500) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125297862) (lf 9371873831031705026614) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 1099008066416705644) (lf 7584194637) (lf 7584194637))) (node (node (lf 119307280490633) (lf 138549404860444) (lf 8707800052675719594040) (lf 119307280490633)) (node (lf 105565532897460) (lf 1135020364117164060) (lf 105565532897460) (lf 105565532897460)) (node (lf 134704470204565) (lf 9298239982621621616704) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419117745) (lf 8707908112678497615880) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1089541) (lf 140204578889967) (lf 1098971778305130538) (lf 1089541)) (node (lf 12282290311) (lf 8855247882485865283600) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744825) (lf 12080021544) (lf 141300197744825) (lf 141300197744825)) (node (lf 16980386013) (lf 950352989795991572) (lf 16980386013) (lf 16980386013))) (node (node (lf 112159850840196) (lf 3211559) (lf 8560081973902582349860) (lf 112159850840196)) (node (lf 1071961176328683662) (lf 954846689523728408) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 128107668971721) (lf 7527109350565335220276) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 1044957720505810986) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371454885892) (lf 3178857) (lf 8560145027595900534826) (lf 83418980840616371454885892)) (node (lf 134702322573461) (lf 138546786926620) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 9371810782835944980538) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574799) (lf 828750301493657608) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3959660571) (lf 837768497676632116) (lf 8781713142954398154832) (lf 3959660571)) (node (lf 855786745484361882) (lf 837756396002148382) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777863) (lf 138551887888456) (lf 1777863) (lf 1777863)) (node (lf 13724936101522781798452) (lf 8707655914397899292686) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 13221798021) (lf 1157564759124345056) (lf 855785095008075832) (lf 13221798021)) (node (lf 26940786647049) (lf 102264245534736) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 954865381221548072) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 122608298491966) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10671480971) (lf 3424567) (lf 7674728330355460833316) (lf 10671480971)) (node (lf 131954281685136) (lf 9371783742546483036184) (lf 131954281685136) (lf 131954281685136)) (node (lf 13893197963) (lf 9371873829932193398836) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 1044957720908464176) (lf 15503777959) (lf 15503777959))) (node (node (lf 3691192343) (lf 3277173) (lf 7674701315354766327856) (lf 3691192343)) (node (lf 34638307680295) (lf 954863182198259740) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573321) (lf 123157785346106) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 6494001586253917896712) (lf 1974385) (lf 1974385))) (node (node (lf 105014166282395) (lf 12886237248) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362510365) (lf 7084369466302363254814) (lf 4362510365) (lf 4362510365)) (node (lf 5973385241) (lf 9371954909019137376334) (lf 5973385241) (lf 5973385241)) (node (lf 17114783987) (lf 6493992585651732906004) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 40133852274697) (lf 3293449) (lf 1071971071261786192) (lf 40133852274697)) (node (lf 7315267627) (lf 7600977371862391160848) (lf 7315267627) (lf 7315267627)) (node (lf 7822338331541218279556) (lf 927851479636181032) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 1004399484933111844) (lf 1925349) (lf 1925349))) (node (node (lf 10805715087) (lf 3375433) (lf 7010528451209908797478) (lf 10805715087)) (node (lf 133603213598867) (lf 7822347312344609701912) (lf 133603213598867) (lf 133603213598867)) (node (lf 130306960629957) (lf 8855274924974350483510) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 140752455139384) (lf 1925227) (lf 1925227))) (node (node (lf 10330428896601853558792) (lf 3539327) (lf 9003056039848619868208) (lf 10330428896601853558792)) (node (lf 1515577) (lf 1135012667535654940) (lf 1515577) (lf 1515577)) (node (lf 8855446076609906966728) (lf 8855355995265201438784) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419363565) (lf 8707655911099364409352) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 123705863905425) (lf 7379382255796850196496) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216705591) (lf 8855301933377975222302) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007691) (lf 139654889193596) (lf 1007691) (lf 1007691)) (node (lf 17114816699) (lf 1153035863748902932) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1335429) (lf 1153060609204256988) (lf 1044926383753330726) (lf 1335429)) (node (lf 125906229436549) (lf 864770297587630096) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292319) (lf 9298239963929923944478) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 1004393985898496014) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171595) (lf 3359007) (lf 6789167521225479897124) (lf 1171595)) (node (lf 16040419495) (lf 918817891967795224) (lf 16040419495) (lf 16040419495)) (node (lf 99135754527527676485877828) (lf 1144037459110920232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 140752454991910) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403094675) (lf 3359067) (lf 6567833617236861780010) (lf 10403094675)) (node (lf 31339638464533) (lf 10603446300) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092016033906830) (lf 123157516910646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873101) (lf 140753462091886) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 119309428072601) (lf 10603487262) (lf 1153051259327840312) (lf 119309428072601)) (node (lf 105565532881048) (lf 1135023662652096540) (lf 105565532881048) (lf 105565532881048)) (node (lf 9002984002601856041108) (lf 7600977402648716738632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464107209818288) (lf 6493920524759159963662) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 2483200005) (lf 9445881518900173848766) (lf 855780696961564720) (lf 2483200005)) (node (lf 1035927981061849222) (lf 6863008529720864587792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115288670369) (lf 864791188308672552) (lf 106115288670369) (lf 106115288670369)) (node (lf 794719) (lf 140751649538068) (lf 794719) (lf 794719))) (node (node (lf 1171471) (lf 3162411) (lf 1153018272636338212) (lf 1171471)) (node (lf 7583703081) (lf 6715425574329711493144) (lf 7583703081) (lf 7583703081)) (node (lf 7969930299079227113608) (lf 105565196386356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 1071979318270083114) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 3244397) (lf 8707908131370195288106) (lf 99516071190661)) (node (lf 134702322458773) (lf 864790088797028380) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 109963645616186) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735783) (lf 1071944681372106760) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550660251) (lf 837769597188259894) (lf 1153055658985029712) (lf 12550660251)) (node (lf 1126002723126591642) (lf 927828389891735582) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023635) (lf 9298086866831360507980) (lf 2023635) (lf 2023635)) (node (lf 139104664576181) (lf 1153035863346249742) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 9597689991) (lf 1157564758318907584) (lf 1071957877122252856) (lf 9597689991)) (node (lf 57727112224777) (lf 7600923328666862616592) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 1135009369000722472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 127558315409512) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 13892837519) (lf 3350935) (lf 8560226089090658467876) (lf 13892837519)) (node (lf 92487031319406406334308386) (lf 8855301930079440338968) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100344827939109294114947140) (lf 9298113875234985246772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 1098994319367241776) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10268893331) (lf 3187075) (lf 1153025970023153712) (lf 10268893331)) (node (lf 101717107957911) (lf 864793387331960860) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573265) (lf 9298239979323086733370) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856913489) (lf 8707610875103090622472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191075032088930599054) (lf 13826023502) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 434205) (lf 100066161770526) (lf 434205) (lf 434205)) (node (lf 15101272277) (lf 9298167936022699835476) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 1153011674492731412) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 79791760605864921497911300) (lf 3375377) (lf 140753058922600) (lf 79791760605864921497911300)) (node (lf 401445) (lf 8265069165716397735952) (lf 401445) (lf 401445)) (node (lf 1630279) (lf 13422362664) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 950373881590972452) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059465) (lf 3375437) (lf 6789194543922755797030) (lf 114908697059465)) (node (lf 8929061900174174208146) (lf 116558433779736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8707854109071898132676) (lf 7600923349557583544374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 1071979319612260414) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330573028832560988168) (lf 837759150552727568) (lf 1153051258790969392) (lf 10330573028832560988168)) (node (lf 35737953558569) (lf 1080973869248479260) (lf 35737953558569) (lf 35737953558569)) (node (lf 696403) (lf 8265069192104676802624) (lf 696403) (lf 696403)) (node (lf 132507192074417) (lf 7674674271766769500168) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1008894837821472912) (lf 83572547584016) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691405495) (lf 8855337962174994251806) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827037) (lf 1004393985495842824) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 765702107344224292) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335431) (lf 14093884496544902398014) (lf 792727003643379754) (lf 1335431)) (node (lf 1026919682161262724) (lf 954842291477217296) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9371810785588751548574) (lf 819754091852234792) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6241820749) (lf 1004403881503293454) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3490079) (lf 8707628904894762926116) (lf 10403045515)) (node (lf 12819161231) (lf 1134990677302804504) (lf 12819161231) (lf 12819161231)) (node (lf 128106595147973) (lf 16912449576) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 950360687853895722) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3375457) (lf 8560081977201117233194) (lf 1220629)) (node (lf 7852171301) (lf 100059182333980) (lf 7852171301) (lf 7852171301)) (node (lf 62127843434573) (lf 138550679928886) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 6051171642093026263048) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7969822190145161576596) (lf 102265520603176) (lf 1153035866970128452) (lf 7969822190145161576596)) (node (lf 3959840811) (lf 1135030259721961500) (lf 3959840811) (lf 3959840811)) (node (lf 729111) (lf 8265069196502723313736) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 936836692953399310) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10000343173) (lf 141304359002305) (lf 1062946279820984368) (lf 10000343173)) (node (lf 57727112241189) (lf 100065222246416) (lf 57727112241189) (lf 57727112241189)) (node (lf 869299194036617376) (lf 1080963973643681832) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843423) (lf 116009618112550) (lf 1843423) (lf 1843423))) (node (node (lf 87420906365067) (lf 3309867) (lf 1153019372147982372) (lf 87420906365067)) (node (lf 35737416572945) (lf 9297969744653746339864) (lf 35737416572945) (lf 35737416572945)) (node (lf 8560262142083443753096) (lf 109963242962996) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 1004403883784994864) (lf 16040927463) (lf 16040927463))) (node (node (lf 810731505810817156) (lf 3441009) (lf 1153055656434892842) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 1008905279020367900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62127843385361) (lf 9298077849736501100602) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114734831) (lf 6493992579054663139336) (lf 17114734831) (lf 17114734831))) (node (node (lf 1279072873654468628) (lf 12215148598) (lf 1153052362060709992) (lf 1279072873654468628)) (node (lf 8389140539) (lf 1134993975837786142) (lf 8389140539) (lf 8389140539)) (node (lf 1826967) (lf 9298167931624653324364) (lf 1826967) (lf 1826967)) (node (lf 139104664330421) (lf 792721505279934484) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 1062953976402378814) (lf 11208351879)) (node (lf 57728185999369) (lf 9371810759746200797200) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 927847081589604392) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191840) (lf 130856850292846) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 44531361898505) (lf 3522881) (lf 8707908128071660404772) (lf 44531361898505)) (node (lf 100617462112403) (lf 7822320290746845429784) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432139) (lf 131953475846196) (lf 14027432139) (lf 14027432139)) (node (lf 132506789404873) (lf 1062965522482430002) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671546515) (lf 3416479) (lf 1153029268558086192) (lf 10671546515)) (node (lf 135802102669479) (lf 1135009369000722460) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912724066449) (lf 7600959383852160712768) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129722695729) (lf 8560054936911655288840) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8191210140077751713934) (lf 15033983072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 7600896314765679738910) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 139652204838996) (lf 15101272217) (lf 15101272217)) (node (lf 8389615675) (lf 8560081965106489327636) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 110511187370119) (lf 3490065) (lf 140753461575790) (lf 110511187370119)) (node (lf 11879669927) (lf 8855446040869469945872) (lf 11879669927) (lf 11879669927)) (node (lf 13490512007) (lf 13690830888) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 1062972118612672548) (lf 1990891) (lf 1990891))) (node (node (lf 14026940553) (lf 3359055) (lf 8560081975002093977638) (lf 14026940553)) (node (lf 31339638579237) (lf 9298239960631389061144) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465414) (lf 9371810780636921724982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 140751649931332) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462613) (lf 878301993096364056) (lf 9002839868166017318962) (lf 101715094462613)) (node (lf 35737953542169) (lf 927853678659469340) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728659) (lf 9371873836529263165504) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 7674701293364533772296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1008911880453030032) (lf 900799095143366672) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12953575607) (lf 112160789856286) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 1004403881100640264) (lf 1810587) (lf 1810587)) (node (lf 141304224768245) (lf 855774099891798052) (lf 141304224768245) (lf 141304224768245)))))) (node (node (node (node (node (lf 90119) (lf 141304224653533) (lf 1071946882005975076) (lf 90119)) (node (lf 1351843) (lf 1134986279256293392) (lf 1351843) (lf 1351843)) (node (lf 140200686117023) (lf 8265096195010743402526) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056403) (lf 936823495659749384) (lf 2056403) (lf 2056403))) (node (node (lf 7379382255801213173892) (lf 3375385) (lf 7674593222366639472676) (lf 7379382255801213173892)) (node (lf 11879637135) (lf 138548129792016) (lf 11879637135) (lf 11879637135)) (node (lf 1646665) (lf 1080980466318344232) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 950352991003951142) (lf 1597603) (lf 1597603))) (node (node (lf 114909770817673) (lf 3293521) (lf 8707691956389057855526) (lf 114909770817673)) (node (lf 7852171315) (lf 86864103194652) (lf 7852171315) (lf 7852171315)) (node (lf 131405666967751) (lf 8265069186607118663734) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 1062977069569114216) (lf 1941613) (lf 1941613))) (node (node (lf 101715631349909) (lf 102265520603164) (lf 1153025970560024632) (lf 101715631349909)) (node (lf 101717107974297) (lf 1144026463994478620) (lf 101717107974297) (lf 101717107974297)) (node (lf 102762974726248130400632852) (lf 9298167925027583557696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314385) (lf 8781587002582412951560) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1335443) (lf 141304358985919) (lf 936842191719497770) (lf 1335443)) (node (lf 10847144904496058220550) (lf 6862999522521609830416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441187619047669808) (lf 954862082686615592) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369885) (lf 140752454795278) (lf 8389369885) (lf 8389369885))) (node (node (lf 13758505093) (lf 3309861) (lf 7010555471708161441828) (lf 13758505093)) (node (lf 1071953479747289230) (lf 837753097467265048) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912455598217) (lf 100067638165556) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 950373881993625642) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801187861) (lf 3514795) (lf 8707664936990316838954) (lf 46732801187861)) (node (lf 134702591025331) (lf 113254932480028) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192783) (lf 8855301948771138011194) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135037413930598604) (lf 738678308946083848) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080612379) (lf 327715) (lf 8781695128555888640080) (lf 2080612379)) (node (lf 138001528610987) (lf 17046683676) (lf 138001528610987) (lf 138001528610987)) (node (lf 103367511432038938879508502) (lf 8855446071655795523656) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9224480056519836713138) (lf 8707601871202370748430) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1613957) (lf 141304224686273) (lf 855781796473192498) (lf 1613957)) (node (lf 57728185999399) (lf 7600896307069098344464) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027619828400288) (lf 900822184887795752) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12986944728738600517712) (lf 116010289201200) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10671497359) (lf 3227955) (lf 8560145024297365651492) (lf 10671497359)) (node (lf 16174817457) (lf 7379535382582227583000) (lf 16174817457) (lf 16174817457)) (node (lf 15772262603) (lf 8265069185507607035956) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 936845485086998576) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087250813060) (lf 3178869) (lf 8560118009296671146032) (lf 954862087250813060)) (node (lf 34638441930791) (lf 837769590141796380) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573325) (lf 116560715481146) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 8707601867903835865096) (lf 16040911055) (lf 16040911055))) (node (node (lf 10551960982613777367054) (lf 878307492936286266) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1024059) (lf 98966650126366) (lf 1024059) (lf 1024059)) (node (lf 1777753) (lf 8855446074954330406990) (lf 1777753) (lf 1777753)) (node (lf 1103514964915290292) (lf 1098966279941685268) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1122313) (lf 3318163) (lf 140750643003460) (lf 1122313)) (node (lf 1053944578863022218) (lf 8855337954478412857360) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 117111747289221) (lf 1135012667535654952) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 950352990869733412) (lf 942183) (lf 942183))) (node (node (lf 10035389090457605750792) (lf 3260741) (lf 1153052357497307172) (lf 10035389090457605750792)) (node (lf 102816619585683) (lf 8855355973274968883224) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027432133) (lf 7084387493895012302902) (lf 14027432133) (lf 14027432133)) (node (lf 128108541542600) (lf 1062965522885083192) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6715326495144419672198) (lf 3441023) (lf 1153035865627951152) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 1008911876090232860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085524113) (lf 9298059838636526469184) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488242360368) (lf 7231916385199915925512) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 123705863954577) (lf 684626310882066448) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823350956087) (lf 7379562407478526738462) (lf 69823350956087) (lf 69823350956087)) (node (lf 761883) (lf 138554572243056) (lf 761883) (lf 761883)) (node (lf 16980598971) (lf 1153019371074240532) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1106053) (lf 1153060609606975708) (lf 792724804620124198) (lf 1106053)) (node (lf 1351717) (lf 810727101253877776) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 9298167906335885885470) (lf 12819325087) (lf 12819325087)) (node (lf 2056347) (lf 140752454746120) (lf 2056347) (lf 2056347))) (node (node (lf 900803498022609028) (lf 3375389) (lf 1153012775078117412) (lf 900803498022609028)) (node (lf 16040468623) (lf 837753097467166744) (lf 16040468623) (lf 16040468623)) (node (lf 57730333745221) (lf 1080987063388209192) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258181) (lf 1004407181648838694) (lf 7047258181) (lf 7047258181))) (node (node (lf 1204243) (lf 3359063) (lf 1153049059096592422) (lf 1204243)) (node (lf 3825639461) (lf 918821190502694940) (lf 3825639461) (lf 3825639461)) (node (lf 8191291231262545068174) (lf 8265096208204882935862) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501005) (lf 140753327775852) (lf 8389501005) (lf 8389501005))) (node (node (lf 119309428007061) (lf 878300893987373086) (lf 1153035866164822072) (lf 119309428007061)) (node (lf 864792845495992472) (lf 1144027563506122780) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9003002018649834406084) (lf 9372026958916594040896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107210014928) (lf 1153049057083326472) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1409359877) (lf 9445881521099734106334) (lf 140748898172970) (lf 1409359877)) (node (lf 15503646887) (lf 98965710602256) (lf 15503646887) (lf 15503646887)) (node (lf 106115691323553) (lf 1135006070465789992) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 950356288330924052) (lf 14832804045) (lf 14832804045))) (node (node (lf 13691388042) (lf 3260711) (lf 8707655926492527198244) (lf 13691388042)) (node (lf 1450033) (lf 1008889885857480728) (lf 1450033) (lf 1450033)) (node (lf 119311039013001) (lf 8264979113515059462196) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 1062965521945559082) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190675) (lf 3211625) (lf 1153029268155433002) (lf 99516071190675)) (node (lf 101716973625493) (lf 139646432772124) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 7600959380553625829434) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 936836692550746120) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3959676955) (lf 1080971125033140276) (lf 9003074071839315427408) (lf 3959676955)) (node (lf 1126004372998078634) (lf 864777994169024542) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023641) (lf 8265069198701746569292) (lf 2023641) (lf 2023641)) (node (lf 112434676543674628493180980) (lf 9002803819577788989454) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1006706695) (lf 1157564759124345024) (lf 936849888300892216) (lf 1006706695)) (node (lf 57727649128485) (lf 9297996761853464100880) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663171) (lf 1008908577555300392) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 116011631378500) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13892706443) (lf 3178809) (lf 8560172045895129923620) (lf 13892706443)) (node (lf 1466419) (lf 7379562404179991855128) (lf 1466419) (lf 1466419)) (node (lf 8634004080183119200394) (lf 8265096207105371308084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 1062965522348212272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080563219) (lf 3309941) (lf 8560145030894435418160) (lf 2080563219)) (node (lf 93696104730989123407855638) (lf 12214255644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595529) (lf 9298167921729048674362) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 6789149491433807593480) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88521357582479) (lf 13087801408) (lf 88521357582479) (lf 88521357582479)) (node (lf 532509) (lf 7600878300367170224158) (lf 532509) (lf 532509)) (node (lf 6510288969) (lf 138552290541646) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 6567779561946705330196) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40134926016521) (lf 3326217) (lf 140751448309840) (lf 40134926016521)) (node (lf 352293) (lf 8265060158517142978576) (lf 352293) (lf 352293)) (node (lf 8412634141899923931268) (lf 954873077803057192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1004403882979688484) (lf 1990885) (lf 1990885))) (node (node (lf 11879456911) (lf 3408201) (lf 8560054953404329705510) (lf 11879456911)) (node (lf 6863008549520194945170) (lf 8855364980474223640600) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832738501) (lf 102266795671606) (lf 14832738501) (lf 14832738501)) (node (lf 7315742763) (lf 1004417078864248894) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330573011789929414664) (lf 89619861667856) (lf 1153049059767681072) (lf 10330573011789929414664)) (node (lf 35737953558581) (lf 1144019866924613660) (lf 35737953558581) (lf 35737953558581)) (node (lf 8855446076609906966672) (lf 112163071557696) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192107217) (lf 8781442887394336833544) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 123708011454617) (lf 7600743184681767469072) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823216705567) (lf 105563719991326) (lf 69823216705567) (lf 69823216705567)) (node (lf 614427) (lf 116009215262728) (lf 614427) (lf 614427)) (node (lf 16846315707) (lf 8707908119275567382548) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1062940782262845478) (lf 1597573)) (node (lf 98967120789636) (lf 900799095143464976) (lf 98967120789636) (lf 98967120789636)) (node (lf 17114325175) (lf 138549069316126) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 950352989393338382) (lf 6510321741) (lf 6510321741))) (node (node (lf 1269899) (lf 3408159) (lf 7010528450110397169700) (lf 1269899)) (node (lf 12819193999) (lf 954846689523630104) (lf 12819193999) (lf 12819193999)) (node (lf 99135164195684672269221896) (lf 16107044904) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 950356289807319082) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3391835) (lf 6789194546121779052586) (lf 12013707411)) (node (lf 64325255864357) (lf 1134993975837704220) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 9298167919530025418806) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 140753864646772) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 119309428007049) (lf 13087522846) (lf 1153029269497610302) (lf 119309428007049)) (node (lf 1531963) (lf 1144030862041055260) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 8265060189303468556360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464106941382832) (lf 738678309348737038) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 4630683653) (lf 9408965512754617893054) (lf 882802294725836848) (lf 4630683653)) (node (lf 26940786663461) (lf 7084369458605781860368) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197695665) (lf 927841584031383592) (lf 141300197695665) (lf 141300197695665)) (node (lf 778319) (lf 140752454844436) (lf 778319) (lf 778319))) (node (node (lf 43432789811215) (lf 3195179) (lf 6789203550022498926628) (lf 43432789811215)) (node (lf 4362477585) (lf 7822230218754297856024) (lf 4362477585) (lf 4362477585)) (node (lf 8560226109437932765320) (lf 7600959377255090946100) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 1098994318964588586) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235077) (lf 3285391) (lf 1153049059365027882) (lf 117108257235077)) (node (lf 828761849185206420) (lf 900818886352863260) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 62127843418129) (lf 9371846811632964010042) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058063) (lf 140748226887688) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550627475) (lf 878304194132918326) (lf 8781713156148537688168) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1008893184392364062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728663) (lf 116561923440716) (lf 1728663) (lf 1728663)) (node (lf 134706483601589) (lf 1153051256509267982) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10134560903) (lf 1157563658807279808) (lf 1098979474886524984) (lf 10134560903)) (node (lf 31339370061833) (lf 8265006115321614434320) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 1144016568389681192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345375905) (lf 129756533358700) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7600770206283894702214) (lf 3375425) (lf 8707800041680603316260) (lf 7600770206283894702214)) (node (lf 92487031301390908245950482) (lf 105563317338136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12249052440094493458500) (lf 123157382692916) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13282160193960349040680) (lf 1099000916437008432) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671562903) (lf 3219847) (lf 7674728336952530599984) (lf 10671562903)) (node (lf 135802102669491) (lf 900822184887795740) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178595473) (lf 9372026955618059157562) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856913457) (lf 1153012773199069192) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8191210140627843104918) (lf 1008922875703066708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1024053) (lf 9297978755151535980574) (lf 1024053) (lf 1024053)) (node (lf 14564368585) (lf 9371954912317672259668) (lf 14564368585) (lf 14564368585)) (node (lf 1144050111280365750) (lf 6494019607249497178132) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 79791760605869319544422404) (lf 3408145) (lf 1071986464424575084) (lf 79791760605869319544422404)) (node (lf 7315267621) (lf 8855364976076177129488) (lf 7315267621) (lf 7315267621)) (node (lf 5302198343) (lf 1135017065582231592) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 1004417077119418404) (lf 1990887) (lf 1990887))) (node (node (lf 114909770817679) (lf 3391821) (lf 7010555472807673069606) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 9371900836136794882072) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1695823) (lf 8265006136212335362102) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 140752455188542) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028832560971784) (lf 927831143100301328) (lf 1153052358302613552) (lf 10330573028832560971784)) (node (lf 35737953558553) (lf 13422362652) (lf 35737953558553) (lf 35737953558553)) (node (lf 1745107) (lf 8855365002464456196160) (lf 1745107) (lf 1745107)) (node (lf 141303419363505) (lf 8560117987306438590472) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1008911880453079192) (lf 79167521783824) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575611) (lf 109961766567966) (lf 12953575611) (lf 12953575611)) (node (lf 1810643) (lf 950352988990685192) (lf 1810643) (lf 1810643)) (node (lf 8389615733) (lf 792723705108496420) (lf 8389615733) (lf 8389615733))))) (node (node (node (node (lf 1597575) (lf 14093884496544365527102) (lf 801734202898137130) (lf 1597575)) (node (lf 1026919682161262724) (lf 1008885487810969616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581121) (lf 837768490630152232) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 1004407180038225934) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3522847) (lf 8781415881189735350308) (lf 11476787339)) (node (lf 16040583335) (lf 6641539518842936737816) (lf 16040583335) (lf 16040583335)) (node (lf 128107132035271) (lf 17046683688) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 1004403883382341674) (lf 15906709733) (lf 15906709733))) (node (node (lf 29139004497941) (lf 3408225) (lf 8707655929791062081578) (lf 29139004497941)) (node (lf 7852171285) (lf 102258474024988) (lf 7852171285) (lf 7852171285)) (node (lf 44535523155985) (lf 139650191573046) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590605) (lf 6493893499862860808200) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7969822186296669536392) (lf 107214866432040) (lf 8707908145663846449220) (lf 7969822186296669536392)) (node (lf 105015911276715) (lf 1144037459110920220) (lf 105015911276715) (lf 105015911276715)) (node (lf 778263) (lf 8855365006862502707272) (lf 778263) (lf 778263)) (node (lf 16846332147) (lf 1062937482520002574) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11074084997) (lf 141304358904033) (lf 1071953479075741744) (lf 11074084997)) (node (lf 31339370061863) (lf 9297978747454954586128) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620231119024) (lf 12214255656) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1827023) (lf 122606687879206) (lf 1827023) (lf 1827023))) (node (node (lf 9731956875) (lf 3178801) (lf 8560118002699601379364) (lf 9731956875)) (node (lf 62126769446953) (lf 9371756720948718764056) (lf 62126769446953) (lf 62126769446953)) (node (lf 1663051) (lf 9298059832039456702516) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 950363986791481392) (lf 16577798375) (lf 16577798375))) (node (node (lf 954846693886673028) (lf 3457393) (lf 8707664940288851722288) (lf 954846693886673028)) (node (lf 1098979476296204436) (lf 1080962874132037660) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 62128917192721) (lf 8265069188806141919290) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 6789140484234552836104) (lf 16175194319) (lf 16175194319))) (node (node (lf 1302559) (lf 13087719478) (lf 1153055660595642472) (lf 1302559)) (node (lf 483381) (lf 1144001175226744862) (lf 483381) (lf 483381)) (node (lf 2023623) (lf 131955086458956) (lf 2023623) (lf 2023623)) (node (lf 134705544077493) (lf 801728704534691860) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 140750240350270) (lf 13355835527)) (node (lf 1400875) (lf 7527172381168909221904) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 954868679756480552) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005126304) (lf 134154579869812) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 44533509398543) (lf 3547567) (lf 1153049058962374692) (lf 44533509398543)) (node (lf 133602945179827) (lf 8265042148516679974936) (lf 133602945179827) (lf 133602945179827)) (node (lf 130305886871749) (lf 9298239976024551850036) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 140752455090226) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12282159251) (lf 3506557) (lf 8560226095687728234544) (lf 12282159251)) (node (lf 105015642841255) (lf 1144016568389681180) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353741) (lf 7822320312737077985344) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 8707628889501600137224) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88521357598865) (lf 16107724912) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356244535) (lf 8264979101420431556638) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564270233) (lf 131956428636256) (lf 14564270233) (lf 14564270233)) (node (lf 8523833403) (lf 8707655917696434176020) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 84122371432581) (lf 3522833) (lf 6272640672762163413028) (lf 84122371432581)) (node (lf 12819243179) (lf 123154966773776) (lf 12819243179) (lf 12819243179)) (node (lf 15503843527) (lf 954876376337989672) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 1071979317867429924) (lf 1925315) (lf 1925315))) (node (node (lf 11879587985) (lf 3440975) (lf 8707655927592038826022) (lf 11879587985)) (node (lf 31339638579221) (lf 9372026936926361485336) (lf 31339638579221) (lf 31339638579221)) (node (lf 100948774286038799349235726) (lf 109963377180726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 1071972723750453328) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520954929289) (lf 13087473688) (lf 1153035865762168882) (lf 88520954929289)) (node (lf 31339638497305) (lf 1008918473160097820) (lf 31339638497305) (lf 31339638497305)) (node (lf 1744981) (lf 8265096213702441074752) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 7674728314962298044424) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 303139) (lf 927820693310242832) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 9298077834343338311710) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827019) (lf 1004407179635572744) (lf 1827019) (lf 1827019)) (node (lf 141304224768237) (lf 882795697656070180) (lf 141304224768237) (lf 141304224768237)))))) (node (node (node (node (node (lf 155655) (lf 139104664527069) (lf 1098968479770247204) (lf 155655)) (node (lf 1368227) (lf 711647908646338576) (lf 1368227) (lf 1368227)) (node (lf 12819325111) (lf 116558836432926) (lf 12819325111) (lf 12819325111)) (node (lf 1728667) (lf 1004417075240370184) (lf 1728667) (lf 1728667))) (node (node (lf 900799099506311300) (lf 3408153) (lf 8560036937906308562980) (lf 900799099506311300)) (node (lf 16040468647) (lf 139647641436176) (lf 16040468647) (lf 16040468647)) (node (lf 57729259987013) (lf 14227767336) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 1004396186532397094) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114910844559497) (lf 3375445) (lf 1153022670817132582) (lf 114910844559497)) (node (lf 29140480991253) (lf 810734797835190300) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532717255) (lf 113261912113206) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930637) (lf 140753059438696) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 119307817394325) (lf 1335324) (lf 1153029269094957112) (lf 119307817394325)) (node (lf 106115288719513) (lf 1008919572671741980) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704738771093) (lf 9371954901322555981888) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419314353) (lf 9002947931467330224136) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1597587) (lf 141304358953199) (lf 1044928582776586282) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 7600869285471334072336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691389105) (lf 1008905279020367912) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305045) (lf 116009215361044) (lf 15101305045) (lf 15101305045))) (node (node (lf 9664807044) (lf 3326245) (lf 7231916400593078714404) (lf 9664807044)) (node (lf 1071961176731369614) (lf 864774695634141208) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 128107668906181) (lf 9297978767246163886132) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 1004417077522071594) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980732527781374738436) (lf 3539297) (lf 8707691958588081111082) (lf 83418980732527781374738436)) (node (lf 99517816152213) (lf 123151745089564) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412305) (lf 105565599039546) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399366860) (lf 765699906710355976) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1946378259) (lf 548904) (lf 9003056057440805912656) (lf 1946378259)) (node (lf 102816351084699) (lf 1144052852273938460) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777875) (lf 123158724870216) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 1153011674090078222) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074183301) (lf 141304224555201) (lf 936846589766008882) (lf 11074183301)) (node (lf 57727112241161) (lf 8264979093723850162192) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 918836583665713192) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 122607358967856) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113810124972175) (lf 3277107) (lf 8707718976887310499876) (lf 113810124972175)) (node (lf 16174686353) (lf 102264782405656) (lf 16174686353) (lf 16174686353)) (node (lf 13758980235) (lf 113261777895476) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 950373882396278832) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 3195253) (lf 8707691961886615994416) (lf 1237015)) (node (lf 31339772698647) (lf 864791188308672540) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595533) (lf 9298113878533520130106) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718415) (lf 8781388844198808289288) (lf 17114718415) (lf 17114718415))) (node (node (lf 86441664369572064459407374) (lf 12483584058) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389091357) (lf 9297969747952281223198) (lf 8389091357) (lf 8389091357)) (node (lf 6510288981) (lf 123159127523406) (lf 6510288981) (lf 6510288981)) (node (lf 1135041811574325428) (lf 140748226986004) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13745036271621) (lf 3547567) (lf 1044949473497514064) (lf 13745036271621)) (node (lf 3288686629) (lf 109960827043856) (lf 3288686629) (lf 3288686629)) (node (lf 125908377182341) (lf 1144019866924613672) (lf 125908377182341) (lf 125908377182341)) (node (lf 106994141370981130044981282) (lf 1004396186398179364) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1225023082331250696) (lf 3293509) (lf 1153055656032239652) (lf 1225023082331250696)) (node (lf 133603213631667) (lf 112160387203096) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832771277) (lf 7600896327959819272246) (lf 14832771277) (lf 14832771277)) (node (lf 131957033582792) (lf 1062972119954849848) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1253401) (lf 3473791) (lf 8707908134668730171440) (lf 1253401)) (node (lf 9076653869361651826838) (lf 1080969471201902620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178546321) (lf 7600977398250670227520) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312604388730732592) (lf 7674638242969750470664) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 123708011454623) (lf 6862873421732043227152) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956063) (lf 7600923336363444011038) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 139654083887216) (lf 1007699) (lf 1007699)) (node (lf 17114816755) (lf 9002839851673342902292) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1138821) (lf 1153060609606910172) (lf 828753601639153702) (lf 1138821)) (node (lf 3557105701) (lf 819734300642836496) (lf 3557105701) (lf 3557105701)) (node (lf 17114325179) (lf 9371954882630858309662) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956932425629850) (lf 122606285078542) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1138699) (lf 3391773) (lf 6494019616045590200356) (lf 1138699)) (node (lf 12819194023) (lf 864774695634042904) (lf 12819194023) (lf 12819194023)) (node (lf 57729259970569) (lf 15033172008) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 1044957720237375526) (lf 7047258149) (lf 7047258149))) (node (node (lf 3422724115) (lf 3424599) (lf 1153051258119880742) (lf 3422724115)) (node (lf 3825639445) (lf 954849988058529820) (lf 3825639445) (lf 3825639445)) (node (lf 8781650092566125297806) (lf 116560447045686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630988) (lf 140753327874156) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 101715631349897) (lf 878301993499017246) (lf 8707908139066776682552) (lf 101715631349897)) (node (lf 101717040857240) (lf 1008922871206674460) (lf 101717040857240) (lf 101717040857240)) (node (lf 8117540287063797563540) (lf 138551351017536) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818464107210014896) (lf 1153051256106614792) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2483101701) (lf 9445881521099733975230) (lf 801737501433020464) (lf 2483101701)) (node (lf 15503515783) (lf 9297969740255699828752) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744817) (lf 1144013269854748712) (lf 141300197744817) (lf 141300197744817)) (node (lf 16980353237) (lf 1004399483859370004) (lf 16980353237) (lf 16980353237))) (node (node (lf 13691338884) (lf 3309863) (lf 8781442902787499622436) (lf 13691338884)) (node (lf 4362477609) (lf 10200875032) (lf 4362477609) (lf 4362477609)) (node (lf 128107132035209) (lf 102266661453876) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 1062972119015325738) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235091) (lf 3309929) (lf 8707800044979138199594) (lf 117108257235091)) (node (lf 134702591025317) (lf 819754091852234780) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 8265042167208377647162) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090831) (lf 1044923083607834632) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671579283) (lf 12080930868) (lf 1153051260938453072) (lf 10671579283)) (node (lf 1126004372998078618) (lf 900806791724859422) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777815) (lf 8855365009061525962828) (lf 1777815) (lf 1777815)) (node (lf 13724936101521842143284) (lf 1153018271159943182) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 2617319431) (lf 1157564759124213952) (lf 1044936279357980728) (lf 2617319431)) (node (lf 31338833158153) (lf 9371783738148436525072) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 1080966172666970152) (lf 1613893) (lf 1613893)) (node (lf 141302345474209) (lf 116012436684880) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10671480967) (lf 3277113) (lf 8707745998485074772004) (lf 10671480967)) (node (lf 32439284441139) (lf 7527136356769936703512) (lf 32439284441139) (lf 32439284441139)) (node (lf 1679437) (lf 8855392017465150701620) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1062972119417978928) (lf 1908841) (lf 1908841))) (node (node (lf 2080563207) (lf 3252619) (lf 8707718983484380266544) (lf 2080563207)) (node (lf 105015777091763) (lf 1135007169977434140) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858284177) (lf 9371954898024021098554) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946257) (lf 7674593206973476683784) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 105014166282383) (lf 1144021520621748288) (lf 105014166282383) (lf 105014166282383)) (node (lf 1024065) (lf 8264961087021922041886) (lf 1024065) (lf 1024065)) (node (lf 6510288921) (lf 139651802185806) (lf 6510288921) (lf 6510288921)) (node (lf 17114783975) (lf 6789140490831622602772) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 1062977066146562152) (lf 40134926082057)) (node (lf 7315218469) (lf 8855355968876922372112) (lf 7315218469) (lf 7315218469)) (node (lf 8412670170696942895236) (lf 1008916274136809512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1004407181514620964) (lf 1876163) (lf 1876163))) (node (node (lf 14026940559) (lf 3424585) (lf 8707628905994274553894) (lf 14026940559)) (node (lf 8929061901273753084066) (lf 113259898847256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15906480325) (lf 9297996782744185028662) (lf 15906480325) (lf 15906480325)) (node (lf 7449960491) (lf 1044957721847988286) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330573028832560988180) (lf 810737552788455440) (lf 8781713125362212110384) (lf 10330573028832560988180)) (node (lf 31339772813353) (lf 927851479636181020) (lf 31339772813353) (lf 31339772813353)) (node (lf 8855446076609906933904) (lf 9298077853035035983936) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107185) (lf 1153018270757289992) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 123708011454609) (lf 7822104113566684741648) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823216672799) (lf 9298023791147809767454) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007643) (lf 122606285029384) (lf 1007643) (lf 1007643)) (node (lf 16846250171) (lf 1153049057888632852) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1138823) (lf 69827243663423) (lf 1071947981517602854) (lf 1138823)) (node (lf 125356406513826) (lf 918813493921382416) (lf 125356406513826) (lf 125356406513826)) (node (lf 140200551833759) (lf 139648580960286) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389402717) (lf 1004396184921784334) (lf 8389402717) (lf 8389402717))) (node (node (lf 1400971) (lf 3440927) (lf 7674611236765148987428) (lf 1400971)) (node (lf 16040583339) (lf 1080947480969052184) (lf 16040583339) (lf 16040583339)) (node (lf 99135754527527676485877768) (lf 1135039055815114792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 1004399485335765034) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013756563) (lf 3440987) (lf 7010555475006696325162) (lf 12013756563)) (node (lf 64325255864341) (lf 1144001175226662940) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523156041) (lf 9371954895824997842998) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 140753864745076) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 6789122479188201341064) (lf 1144021518340046878) (lf 1153035866567475262) (lf 6789122479188201341064)) (node (lf 4228341811) (lf 1080987063388209180) (lf 4228341811) (lf 4228341811)) (node (lf 729159) (lf 8855355999663247949896) (lf 729159) (lf 729159)) (node (lf 9445818463007429755056) (lf 792721504877281294) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 4630814725) (lf 141304359002353) (lf 936845490254381104) (lf 4630814725)) (node (lf 31338833174565) (lf 8264961079325340647440) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197695649) (lf 954863182198259752) (lf 141300197695649) (lf 141300197695649)) (node (lf 1040479) (lf 116009483894820) (lf 1040479) (lf 1040479))) (node (node (lf 9961593089371192508422) (lf 3244331) (lf 8707664933691781955620) (lf 9961593089371192508422)) (node (lf 7583834161) (lf 8264952076524132401176) (lf 7583834161) (lf 7583834161)) (node (lf 8560262138234951729288) (lf 7822320306140008218676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 140751649718314) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136316053) (lf 3375473) (lf 9003074050948594499626) (lf 117110136316053)) (node (lf 1098979476296319140) (lf 918833285130780700) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 62128917192777) (lf 8855355991966666555450) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 6125057697579801018376) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627467) (lf 878307492667850806) (lf 9003074085033454960744) (lf 12550627467)) (node (lf 532539) (lf 1080950779504033822) (lf 532539) (lf 532539)) (node (lf 1827015) (lf 8855446073854818779212) (lf 1827015) (lf 1827015)) (node (lf 139104664461525) (lf 738678309751390228) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 140749837697080) (lf 11208302727)) (node (lf 57728186064937) (lf 8855301925681393827856) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115943859833552900) (lf 900825483422728232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005191888) (lf 129757338665068) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1187857) (lf 3440961) (lf 8781587017975575740452) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 9298023787849274884120) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12249124504285802504266) (lf 9298167918430513791028) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 108807456308923179341512744) (lf 140751649767472) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893319) (lf 3375485) (lf 8560172052492199690288) (lf 10268893319)) (node (lf 105015777091751) (lf 927843783054671900) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 138550948364346) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856716849) (lf 6494019600652427411464) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8191210140627843104910) (lf 1008922877850550356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389042205) (lf 9371765731446508404766) (lf 8389042205) (lf 8389042205)) (node (lf 14564368537) (lf 131955623329876) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 1153014973027663892) (lf 2056315) (lf 2056315)))) (node (node (node (lf 84122371432583) (lf 3440913) (lf 1099008062188847212) (lf 84122371432583)) (node (lf 892977) (lf 9298086833846011674640) (lf 892977) (lf 892977)) (node (lf 13893181639) (lf 1008918473160097832) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 1044957720103157796) (lf 1892547) (lf 1892547))) (node (node (lf 10805715081) (lf 3457357) (lf 7231916401692590342182) (lf 10805715081)) (node (lf 1482805) (lf 123155503644696) (lf 1482805) (lf 1482805)) (node (lf 61028331806735) (lf 8855301946572114755638) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726059) (lf 1062965523690389572) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520954929301) (lf 1080953530431176720) (lf 1153055656837546032) (lf 88520954929301)) (node (lf 31339772715033) (lf 1135017065582231580) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728707) (lf 113262583201856) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 8707691939896383438856) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1008911880453079184) (lf 810727101253779472) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691405471) (lf 9298059819944828796958) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810635) (lf 1004396184519131144) (lf 1810635) (lf 1810635)) (node (lf 8389566573) (lf 801730904363253796) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1204363) (lf 14093884494345342271550) (lf 828755800662409258) (lf 1204363)) (node (lf 1368103) (lf 1080943082922639376) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 864790088797028392) (lf 4362592313) (lf 4362592313)) (node (lf 6241820701) (lf 1004417075643023374) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476885643) (lf 3178789) (lf 1153014974101405732) (lf 11476885643)) (node (lf 16040386703) (lf 6862900447727854010392) (lf 16040386703) (lf 16040386703)) (node (lf 114912455614601) (lf 1144052852273938472) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 950363986388828202) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190542357) (lf 3440993) (lf 8781442906086034505770) (lf 46731190542357)) (node (lf 64324987297813) (lf 105557411561500) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412361) (lf 7379562422871689527354) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399416036) (lf 7674485120582419595272) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7969822190145161576584) (lf 105564055535656) (lf 1153049061109858372) (lf 7969822190145161576584)) (node (lf 105015911276699) (lf 16107044892) (lf 105015911276699) (lf 105015911276699)) (node (lf 974919) (lf 113263120072776) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 1071944681774759950) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221568645) (lf 141304358904001) (lf 1098975076840013872) (lf 13221568645)) (node (lf 26940786663433) (lf 9371765723749927010320) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231119008) (lf 1135007169977434152) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2089183) (lf 116009886548010) (lf 2089183) (lf 2089183))) (node (node (lf 87420906365063) (lf 3309873) (lf 8707691955289546227748) (lf 87420906365063)) (node (lf 62125695639569) (lf 6863008534118911098904) (lf 62125695639569) (lf 62125695639569)) (node (lf 5302231115) (lf 8265060178308352278580) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1004407182319927344) (lf 15638257863) (lf 15638257863))) (node (node (lf 954862087250813074) (lf 3482023) (lf 1153019372953288752) (lf 954862087250813074)) (node (lf 1499191) (lf 12080021532) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461298487368) (lf 8855364999165921312826) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 17114718443) (lf 7231862342004387381256) (lf 17114718443) (lf 17114718443))) (node (node (lf 10551960965571011592206) (lf 1135007169977434147) (lf 1153052362329145452) (lf 10551960965571011592206)) (node (lf 3959857181) (lf 7600869293167915466782) (lf 3959857181) (lf 3959857181)) (node (lf 1630359) (lf 138552156323916) (lf 1630359) (lf 1630359)) (node (lf 1135041812513980628) (lf 828750302298963988) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11208417415) (lf 3227907) (lf 936856485370658884) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 7600959357463881646096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 125908377215173) (lf 1008911876090232872) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397715736690848) (lf 17181597856) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 44533509398537) (lf 3178821) (lf 8781713118765142343716) (lf 44533509398537)) (node (lf 102816485367955) (lf 8855337958876459368472) (lf 102816485367955) (lf 102816485367955)) (node (lf 13758980293) (lf 138550545711156) (lf 13758980293) (lf 13758980293)) (node (lf 1080992019110461640) (lf 1004407182856798264) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671546503) (lf 3359103) (lf 8707800048277673082928) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 900825483422728220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556881) (lf 8265042170506912530496) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129454063665) (lf 1153014972222357512) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 106113677910169) (lf 16912769148) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356244511) (lf 8855274911780210950174) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008925627771322520) (lf 138553498501216) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17114833147) (lf 1153018271562596372) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 110511187370117) (lf 3178773) (lf 6494001601647080685604) (lf 110511187370117)) (node (lf 11879669903) (lf 9298167898639304491024) (lf 11879669903) (lf 11879669903)) (node (lf 13893165191) (lf 1008919572671741992) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 1099000915631702052) (lf 1925283) (lf 1925283))) (node (node (lf 14027071633) (lf 3457359) (lf 8781442903887011250214) (lf 14027071633)) (node (lf 64325255864371) (lf 138548666662936) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644900102929465358) (lf 9298059833138968330294) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 1071979320820219984) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715631349911) (lf 10939072540) (lf 1153049059901898802) (lf 101715631349911)) (node (lf 35737953443865) (lf 1080976068271767580) (lf 35737953443865) (lf 35737953443865)) (node (lf 64327135043605) (lf 116561118134336) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347153) (lf 1153029265873731592) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 319523) (lf 1008885487810871312) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 8265069173412979130398) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 1004410478170505224) (lf 2056415) (lf 2056415)) (node (lf 139105067245805) (lf 936838893184614436) (lf 139105067245805) (lf 139105067245805)))))))
set_option maxRecDepth 524288 in
private def p36842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8421a4d26f249e0d2492182caa4df023c9378f408cc7198c114526f84f23e0a936c60f238a137c057526b84160c943cf82f091cf24644735269916a227a933c08f1e8209b47ac524b8d3a492a932c0af24c71384278860e983b11e425c43b9983e30741dc8b18a4c3045492fc0410275497621a8f88a4b7082c0478f4104da09e47ac8f8324ab025c92a525988f600a2929c4470afe1152790c69d129111c6352808f1e8200ac01b80331efa3c84224858b08e1493e0478f411ecf09cc7b3524d8baa170a923c69d0dc148ee3b486e280c3018411952378de21c7a702c1b7036a00a2700c3f50755252e3778f8490af215c00548c1836a0eba42dc85b0015222e354871e90bb07fc1a2822304421ae40288f8505323c7a376c6ed058113ae224847189de11c226ec4eb09ba183a047c205249a023c42e8f6690cf254c460486582e6219c445412b8f5a04ac409c8651299202e40585f91025252636086e0928f1124238493380c2170a430c93310c225243d548bd926a252a459c8b312a6237a10ec205043922d64a988a890d3081402586af0435218e35d86e090bb1aa413b8f8290b31bcc37a860e8ddb22a44a988bc868f1a1c01482310d0e00a43e9816306cd0d063cf87c0815320047c4408fa4763dcc1a08f21061e0d1c92383470dda02a404746ed84022172054c39910b9023e1a08f21068e48e47be86111f0e15fc34b82050152003c04782190d523e0c13d8f590dda097c4598859128a1ebe3fb87ae81530d0491c8f7d0c223e1c102804304321aa47c18f210afe1a5c01a84470fee1ebc4a5886311ca115c79684cf01fa02a242ec27b1eb11a2e1028218868f0d1c7c386118d5a121e102924c86931e047c443479e9e08149298347249e3e021a3d23b1ee60d147bd81ff0d6e09141a387f30fee3e0c7c486a90f021c7c37586f71eb20a2478f8091246e22ac42e88b5078a097a1a3d23b1ee61a2c1a08f21048a1adc4a386d9090a49643d7894b10c6239436a8349068e1e9c92d848d090e3df2246c44900961abc236448786823c8424292590f4e38147008e03089e123424385a5121a21a448d861124763dcc1228c868c231654308862f0c4e191c6ef525b86823c84267925b1efa111c01a8456a4b748ec7b983451ef60d04701844900961abc237862d0b22174c92d84ef1f05496e3a5874d1f123e1421788299052214a92cc57d0afe3df492bc44900961abc2374947a4763dcc34583451ef60d04790892d10ba251c3d7857d0afe3df4224804b0d5e11c42778f8304e209f47ac52558dee0992929cf4f06823c8491d8f7324723df42238697006a15fc9288f810d6e091492987af0fe64954454885911be24ac22b86d5099e1d2c38387231f0549567b982450d6e220e0ff822290cb21944415253848a1adc0ff894510b222a41115251840a493e351924d80860862925c721249319cc3704341840a011c1a08f830d520862461c8ab12aa230a1a0c04724763dcc102924505ee0c9c1998f711f0e1fdc10187990d22086433586a31f021eac4a28859115223049208f4f06820b4c1ca839b1eb2025c13243418682491e1418f7aa483080c1228343248149160238215840a0852921c0fd1e59490625d800705a948fe2d7836691c7253c471523d8f3e0bca91dc04324723df4102821504320bdc1968321065e1a243548f211ee23e1c7c1810f0afe080c3cc87f70f5a251442c88c105ae0e6c1cb8f5904fa3dea91cc20500961abc10c40a18e020284132421d8d5a1e7c179801104391c9e31385d30cb11c8e391866b0e4d48de1008051044948d6439923392c2224a918c6a7101148b62d2889712a2243a914c3290f89297e52f922d245214b428b8a7494bf48c49148a650a36297a918d2311b2e14746ce52318a6a14a46c9522f945a29e43d48a84a45b14ec29785231b5d48ae5168ab900d632ea914ca6b14de148452e5227809e1adc11252258142183a911c79f0d3e1efa910c6870e6a1c82374c6e917e923c649f88f0a43f18ec2ec85650cb11ba65dc86d118211b9e37486690dcd487612082351e85486e31d85450986143290cc63d23e5485e85684d1215148560ff81fd040241f2253c097014d126e253849b0b85484e7618ec10b854846908875f0eba463a908d1450eb2451a907c7ef0fda1a1a906d1df03b6482e0d8802889771adc11344b5897616ac25a46fb8df61be430752098bba0672903c5dd033d481648e920392b62422900c61f0b06242e0dd890b12a222428ffc6190376191c8fec88f23f7256c48e44d5897e13528fcc4cb0a2516762d1859d103547de31e84770986150c28651f58c76152c8f9c4770a2147c63f58830a3df18ec2ab86290cad47b63f28810a3d7130c27951e98c7e1f443f5883523cf0a641d851e59e963d841228f68a3c7224c4b08884a3c318e40d687dd03860eb640d81a1913624944b44197834216bc0cb43ab875a18341d551df82b606bc0ed51dd8d3e1b7a8edc71523b31c7434351d18c7206948e851d7836607528eac4470a6e14c422951d3936226bc34351d187c647328e7c6330b8e184c3244371a3a2473c67c83711965474656a8ac106da2ae28e7c37b06ea32928e6c1510381472e319853d0b9e19328e4c6150c6614cc8e3c5cf0c89471604a80990c1d470e33f866b008e08728e0c11505e1) (ReplayFast.packedGroup 6 0x258447d535d8fca49ba0bac039014d05ae0ba859b02d54d6e42192f8a53b18ec0f0929ca6ab18fc9aa52898aea4a229acc51d01c522a62ba88a8a6af01140535355906e1cec418493d927e24f29a9c6310e3620229a8c14b25594d0616c9340a69f117c2c650f59ec643d411c90a4919323244b0934d91aa1092975c5cb25d54b7e2ba862f25bd4d2e1488366a69300f419e51e5a1f6096c8f253478c62203a9a2c54d24314d0e38d863110214d061c288b8a3d3102c0d991e9266d4cfe1f683ad8c6e0eb299ec2d907560a4c1af533ba6720ce43da87bd0d0d4ce609c813100514cde32081610366076a99ac5bf0b7a0d8a999c62f10214cc642282c50879199e3e8863f0ccd4cbe261860e8ccf102c33387eb264e20d2996c12f00514cae3828810a6530cf41a8833aa64f1cec42a53258f621a1a991c159070a0d7c1b185ad261a08ac0ce813300514c861d5836184f60d7e1af85c106c14c7e30f811f02923c8298ec83f087d0eb61d681c0a6371f44979531982b24c5e2eb819aa5e718fc41d92f2a62b17e42fd83ae9ee319047b853138816199a463c1c1118e109292dc5fb0be6496a988c081240d4c3e31d884925c94c3603e807700514c2e422930985921112983c5dd03354c1601c80aaa6071cfc980490d92c224342d253018f961f3c34352ff901a203c37892fd8d4a1c8297dc5ef1ef916462eb8590a5f318ec2b185d90cad4bde1808ff891b7237446d52f592ce23fe49f88fea5e71f7c41752f180d605ca977c7bb0c5e2032976d23906794bae08f816ea55318e41f792a8a5d30e2422252e787f21102972c5690cb9479e8f3928ea5c3211c97052e38c8210448eb52e18c56196a96fc1370b214b6690792d88c8b173429b8644a5bb031c8fb52db8af2183a96cc407075e0ec41738f72a5af1b0437152d58a7201ac00252d3a38a00a2968c3fb087d4b3e3f0880ca59b155428852cb8fb23df2964c6290aba195a963c2c308794b162d0816ca58701ac0b652c1880210fa95fc6a3042d4aee32092baa5531f6495491cca57b173429c8646a5770fdc8eb527d819247da7acc6191eb1248e06281fa9127235446c8961124a224c491927d03814ae62fd860d102149762ba925ca56f3d640a489270382227646e889ca56b18a42af8658a567183440652b1863642ea957c34d1197254446552ad8c32173c7ac816f2557247c444c95111114aa60d08f7ca54f18ac952c7e510194a8e46a88d912c2249444989230382179432448c5918a257a950c641081a475a94fc641253b103445b529b8c7e10140ea860d105d49ae9358892a5331fa43f38686a52f010409d9295803e02ba949c5790fce1e92948c69d0dc54a3e31f87eb082220d2946c5750c5a1642945c5750b214a2622c858ca50f1a7438f52858aea1632941c92512450026378876900114a0608a82ec910f223c44351e3a3c605ba046c63f08321cec419408b81160034046527f8c56203291dc6bb0d3a48ea93ec59b0c9149ee39f87430d0d49e60358494a4ef0a4c1d5527185b20eaa937c2d9075d1cce39687330d0d381e31b8e06a4d7258448d52678c820ff492dc16103a9381e324891b12c2224c4af8e069e43172c2b98f20a49f246c921c96112bd47ee16c83629f131f947c3c6310e36203a7c2c6370f920f9440d4f8382e60c3c0b64f7d8c6e1f241f7881a9ef708b47b9c2630d0d3dc6204816123ad3d9e11683689eb3173c324495992b62562484c49911db24244ad88ec9e9f15cc2e385851e5b48148e74f218b0a05bc78fc90912b6221a703c1c10b46206a701c40f105d252e35d882c925347ec4ac48cf82b2066a44dc9251135223e4ad888e918f224c462c96111a922e60ac87d106c522de0aa91d68e4f18ec39348ad83620752454c62d08b2163a42ec6cb0d92170a333c7eb0cc71f4441744bba4d61e7c013868680c3081c365806088e319ec33f811705e500160478f41000a3d9a16bc041015d02c62df84b281531a7c37040098d3a1c82002c85d1ef602c47b8839701623dc40548f870f32023c7a08699061207f42388f59000a3d3c143828511523e1478f809104be22dc4a788c512520b5c00484bb0ccd00162388f5901623dc40548f870f32023c7a0830910ba3dec0fe834b05a6231c49a88ad1172198c78f828d1f0a1bbc35c80048cc70244028866304bd11c60588f7101523e1c3cc808f1e820c2442e8f7b03fa09fc13d82811e3e3d3c7c2834b00a21ae416988c3045102a60478f4108e21a2434a868f1f063e043be92670dee02a438f48a984f60a1c4a58f5889771ad47c088a304de3e0a238d26f08e222a425d8f80919b03b405344bb90ba3dec0588f71011e3d040fe830104da3d6413f827b1e3e3d3c028834b047612ec934821091531df492188cd05950016114800504bd2176933808f1e8209f47b340b18162493a1a4c09f0c1d02c692d808f1e82380c703827904da3e0c7ac83a70752498c92183491ee6023c7a081fd012e02ac186802b008a3df434d827b10ba3d3c454823724e102b6056800f0161233679684391f11228e3be8f2084471e0442a422183fa23344678953126a22a44518223044219840008210a4e7082c93952758d561f02939c115065648f292ec6270b2121760478f4104f609f47a78f7b046e21721a4d24f24ba0d22938c953113e)) (q (ReplayFast.packedGroup 6 0x471405552fba466490c478d2fb239916962d288f1092d48062e9920089931324397850aa82350148cd540f8366076aa06c01f0275255633a87be91fb225c47e8954a81711dc28654098fbe214aa03c47509f9501601f846a810b014c9108084a80716bc0ed54018d4a1c7a9ffc093015d47860b191e0a7fb032428753fb8192042a9fcc149034a06fa9fbc73d0a1d4fd63ec87f8a7e7186432481a527e3246c91981bea49f493c32453efa406247432444938c3611442498582a7db056c01453eb8fb2206a9f4c85f12ca140a9f3c6ab08d91f1e261850a8f871f1c33687c2a7cb1f741f483aca7c711d425f84fca7c317b427e52058c8e48142c253df82b604629eec595091a0cf29edc70510154af6311811f25d6114495e53d98fa220ba9ebc83926254f56350846c90ff025c057485790ae21fa9e9c6fd04c920b63ef882ca7a312fc27d53cf8c324f229e0c2d906bd4ec6024846ca71f031499b52cd8986143295ecf1f0b054ab639584faa5471a84234495192a21e52913c4770961471e1bb91c6a44300ec01f858ea43b058c906c0590b8548063138656a3ff011c2c951e182ba00a27a7c4d309f6258647d88f292b73b249c749558c6a4f024a9c5d7276116362ba858c92a31bc4910494f8c664ab249fc6332545224e3198892926b190490649318ae64802492c63323fd24663098f4e8977082c25d491787da478248ac63d2599244e31992bc904320ec973464d847e487216ac247244d070e31c81c285a718cc326420384060b52168c20305a5097e10182d0844b07fc112422983fe08a2100c20104bd114e223845288ab111c22a4457888e115a27ec63509f916162b985848b0315cc2c0464b8c66192a40dc6371035071e31c81c6837f18e40df41c58c72071240ec6371039206631b88188a0718dc41045018c6a140a27fc6350a0113ee31a84fa842318d427f41fd83fa084243dc92510f5002e4a7800a90b7255442d48e192aa2382450c955114123de49f88f690f324fc43c485f92a2217a487c95b121d23d64ad88f49223258448848d391a624c2474c8d311d1241648c890490e32464438486b923221aa440c9351101215e4a988568be3245c2f84911922617c2487c9150be1169648885a490bf243c2d2400b90be002a99fc7dd035a4cfa9e6c6b7044f07fc11346458c6619129e5c151038318e40e053c98b9e191e3198646a6ab007c17952898baa18b4944481f8c6e207a9a7c62f269d252e31f894aa56b18ec95a530f8fbe4d52456c64111594b860f7930ea503082c940523d8c764b828fcc20b247947c631f91f09e8318f48fc421b840a086a234c44908d111be224846e8f4b15e43d241198af6046210bc205042d08ce10382328cbb18ec32e465b8c76196a32cc63b0cb1195e31d86568b2b15d42ca458f8aea163a2c9c5750b25133622684cc88d71124235446d889211b2286c63d0a19197e31d865e8907112c241426584120992287c63d0a1d142e31e850a8a2318f428845138c7a144a41ac63f106920b631f882c906318fc418408f811e3d02179c20b05e50bd610582f485e3082c17842ed84160bb2177c20b05dd470610591c083b319040ec41d38c82074a8ebc64123ad075632081d483af19040eb482f8c7e20ba419c63f10654ebe2ec93aea66f102499b531b87fe4c6a949c7cb2525495610492548143082405051ef8bb247ba8efc64123bd4f1e064921aa78b058420981db8c82076a9e1c4790b854f060df85ed09f9471e0a585cf0c6605cc95591c6a77f173c8e7886590ca249a9dec22d0d994eee01c8082a773156c25953b78cea1b829a7c5750f6e4d3a4a5c7cf12954ed635e86e4a76718f423b85c2a763066c0cf812f26193b4e2bf8ed2a75f18ec31485570cb14d46319837726a14b260d292a892771d94477c93b11dd23e649288f89c0718ec96448ed8c7e1fac701449391da124a7acc6331eb102ee05d80bf00514eb616c9314a75712d4259869f0d7e1b829d4c15525c519263198648a74f130c314854509e54e9691c8334916f18ec0f088b6a7470e1409b9318a74309ec1d5539f8c7205240e052bf840a4afa9cec88902e523164628424a7371f8c3f08686a7331524279539792a223ba9cad2ab02d54e4638b9390a72720dc3ef8f86a6b718ac9ad52b38bf64aca9c8c7110d0d257e4b0863712be206a9c3c63f0e764e1a9c7cec721f201842e1538d8fba18dc1f587c910354e2e30c87dd03560fb4703ce070b3616641d652e58c760794972538981fe13ca96fc5d725bd198e32084170cc54e1e20c8830a70b23ec47551f38c8247ca9c1c0a5005147ce06991f28b0715cc2c1458d8b1a4a2422f8720a70318ec32d86570ad207c29bfc61f1e43047c790537d80da039a463c639118d4dee3789300a6f3063c7b4537788ea125a49dc95112754dd60f5921e857b0dcc15e8424a6e7081419b5371808e04f210cc33704320ce29a0c40b26814d9e3f29366a6df18640d292b78c724ada9b6c2d9080e4d740da81b726454b7e3dd92dea6d71a74343416f829205ba2c8c5750c5e16429b4c0810ace042a9b3c40f26a9473631c83ef23994c4e31f9312a6cb096c7a45363880e4d729b0c5730236161210cc04704314d7e0cb819902b20e2a46ec5dd0102042c04980af008a010425985bf033121f646e887c91f7) (q (ReplayFast.packedGroup 6 0x564c980801d2b110c5e8e29557014d0c4eacb831321720c5c7e64313862a0c4c7f15597a2f63f8418f90b4ab2b16b498792850d4e564a962d263014e4b140dc5593804a009c98055918082050aac7c013002a4c02ac6c6270ba6196aac5c6bd0fa9562609d80290892163aac3c0490051561631787170f6e2022ac1c2110bc2191aac0c11b115155fe41888330f9e4a62abec5af250955ee30a8646aaf3101405d5577808a50d2abac0470b2955ce023804b0b1d52fea5f8648aae303fc8b2556f8e121c2c66154438e8e47c244ac8950c46510a54ed2c9153955b63cf956b8d4a1f02ab1c5d30c4e4c3e942956325154bfe21b930f25fd55a60d981f2aacf1f04355858eaacb4a2c94281152ac7012409d55618bf217ec1d8555f878e32b2a52c3ef294a521aaaed1df2aba076c49a860b08fe1432aaec5bf02be1434265c4cb0051556e288850f0b7e182c0ed48a98baa22a2aacc5d50971555e0209555808a163a05dd5370176482ea9b81d903ae057c9055553a60220caaa8c0bd018200a2aa7c0450051553602194fca79f4f3c975554b905e4c0e9818830aa93173c324554783fa1b5c46988a6aa8b078c96255438c1213caaa0c3f703660ebaa9fc1b303ad54f62d785bf096d4d4e279860926a549ae93593ca818711fc061850caa1f54f4181950eaa7b3ef418c8ff6aa7721147c355398532076aa9bc1af02b60752a9ac7a912314fbe30993ee869b1f241a653df835e4f7aa99c3f703ad54c60a494e8aa5f0c141a651d98de247629edc3bf1ab124962e3861f0a66191c492891d0bda23d490184d727b61612a96c86b125d54ae0a5894eaa531f941d75527836a0bc2a7bc14b29ed525e97987df0f962034a4b880eaa4b3344a91c3d71bb14fb60af93eca55b14b425f84752559548606281d6aa2f18a4a8b551f877e2f828f1c11f0b9606948f1551d87ea110294dc84125354b1620080c503b14a6e962865b0b5a16bc94d52c58bf617e420292c5080a20baa8dc40103b153c631494f0aa3317642b2865e8b4b18d423a85a49e43187c0a58f20aa2f157c32e55158bb2158c32f55138cf61c82a88c4031065543e1808fb6aa1b100c22051e382a2478c9e55503aa06353aa85d2b10dbe542633a87c4aa0f011ca82c6ad0435540e1f48c0eaa0305248f1939ea7d311d49f454f58bc61922255c15102962a8224ec4ab093a170aa6bc6bf0d7a170a56ed4d70b8e172c2e48adca9af2bcc2e78dd0a5631a7ca6b518184da09cc89150e7a1ce0c1495850e7a302439aa79d4f329e953fe38d80aa92bf257c32354f3860a53caa7ec6a9043553d6a7a9048a9f73c3c3fb8f16a9f311442c154f782922f4aa7ac301200d53ce18d8ff6a3030c048c054f18aba1972a77c5d90cb553b63e492af12c953ae29e864aa9d304744a754e78f72202aa12d35b0c56157438d94251f0d539638d91eaa75b0fcc9d6495f92be246aa71c06902d50516318871b09e504fe0a28011027d53862998924a9bf047c4a754dd81a647daa4cc7df07f2526495252ff8fbe10a497f92f3101a203c38a86a526014c861f983832641536e0d2890b8b96047c30f890b0b094f6e3d393da9ef71ee47bd54d98086029aa6bc69d101553560698512a9a70ff41c1933705b20d7c14883aaa9a31bdc44554cf8e7620c2a66c5f70cad532e1708686a9930e0ca6154c78f3e1f12a62c88902d9530e1fd9330a983473ca5fd2fb123552f62a3850ea977015c9dd54b9889a183aa5bc6ad0f7d52d639d8832a96720fc1fc94b18e7647c2a57c92710fa0392a56c2c529570fd421e54a98c26191aa53c7390a1549ae93591cea94b068440f54a3880620c297fc7df08524bfc41854a18d9e1d928fdc5af0b5a0fcc8fd549f92ca23c2a4ec1b326b94dc616c935d06720cdc0899370a93706b41f687dd1c0d526640786a525e64dec41854978d4a1f12a4ac27b08794c8616c93210879524e3f583aea88f02d4a238210a923098c1d8548f816a06faa46c24b2291471e03491c6a917456c2bf8fdea9131a9c2365487834a4732a42c1a50381520e24185c2a7cb05449f2496192c2135aa26d44d037d520634f91dd28ff19d43e051fda3fa1922a3ec79d0f8151ee0ab8086a8f3024c05354778fd620d2a3ac159033d51ce23b850aa8e3476c9cd8808a8df4a0c325546d897e2442a35c5ad0b820662a34c71b0ac21e5aa33c04508d551962e0819aa8c70114355846ea7a311d49e853efa7de1612a30c1db28bf032c0678028a7ef151c26193f6a3d7151c8f5545d8e7a2452a2dc2e70f4951662d585bf0339515e2618512a8ab1abc4a35453866a488c19e54518b82067aa27c8ff124151362d084fca8970fa40d693caa8931cac27f82110b42511e2f681bea88b11dc2b65443911e06ea9e7d2ab279d51062de8512a87f105c0ea543d91fe259c40f490988a2186c4848582a8771ca440c5439808a11b2a1bc73d0a1523f644488fca86b024c05552c58b82075224cc499092e15fc962543382c21f4420b8362a8631f4420b8834a7cb06b49f2542f803204eaa16c7eb105d50ae4b2814b10bd50a647f8898a84f4e6c30753618f4e4d82a12c60909e60114237542389e650860499356a69300ec9a4541f8082029aa0ed4192837476c40854198f9a0b743d245eb8bd62062a0bc5ef1035505613083b0a827) (ReplayFast.packedGroup 6 0x1f3c3e5883b0fbe20c498d899d088210f4876912b229a266c875873b0e8e4bfc31591d918f644f42b584ab0f72525c52f915d04e6434a255c83b0fbe266c87588310e76267421e844125fe18ac3a392f30f961f3c876914d23b244f42b58c7b2256266498d80ad087a0dac22081e903c643bc07b8097015e010425590fb2156455c8b58fdb1ed245742bf8239091631b2255cadd04e63d0c843823f095544f62de85ad2279476635386ab101531ee41d899d087a110497f862b0fbe20c43a3873b133643ac97987cb0f9e45342de85ad18f644f625b84b1020a15b263dc83b133a10f422092ff0c561f7c4cd90eb25e620c4876912b13324c6c89e9497071e063c7a58c2b14422ca463d8c8f2122321a89ec83b0fbe266c8758831133a10f422092ff0c564bcc876912b06d6266498d8389227a078c056513d95ba07cc25580f71e973d2c126824104b23cda7a5d13d04a608ec7a5513da27a3cea255cb2918f630f46438c73155e12ac95e514da5621ccc4dd512b8f9644ac40586f12b6544ae356832f0f8943be877826904e64262877d0ab04da446a876c7df107618bc977937aa1d718c438e880e988f00ec044499d93364bcc3e787cb10761f7c418899d23b230c616180ac963b0cf44dac11505e9267641d880b0f720b0cacd499ba5e620ec3ef9302933320ec3ef8831050e20ec97987cf2636110421e8233001a005c97f897b8c6202ba167c6a91015006e97987cf10761f7c418931b136a006c1198999001a005c38e80ae8037006c167883b0fbe20c41668281087a0e241b5820925de266c1d79315036625eca4c880d095625f44ec89890f4e4dfa4cdc2cf10761f7c41882cd136a1bc4140843d07124bccad992ef04ca431c007801f0f72260e09e833a803720ec3ef883125e61f3c4da95af0de256cc00d8983059e0b343e585bd0b5a0eac39d87471862266c4e38d5113924c048ec86d10f721a9c6238d3293374bcc41d87df106226d437895b300360b3c97782cd0f9e1f2c98d899d13364c048ec87b9101a0cdc315836b07122c72623c80d096e12c431580fb0ad930c6843826d21d92c766238c31189e312c58e8c4d154a14c40a593ce936703b4080850c803720ec3ef8831136a1bc44c192f30f9e4c6c1ca90eb0036431c11989b2a1d70e5441d87df106226d43788983059e4bbc16692f30f9e4c6c3dc86a906760cdc1c489b9046626cc1328d39801e007c09e49b9801a006409e49b590761f7c407863126364bcc41882cf1306202c16693150f72431c3e58999136626d44dc872d2b1e564c05780210e6526e66a8870b1a7126d6877827104da121c84449b387360e5c87549998f9e08cc39f801a930720ec3ef82cf059a4bcc418931b1332260c407880b262a1ee439f834b072e26cc4da9300930720ec3ef88310de226641a582cf059a4bcc3e787cb263656cc4c1843d066e1dbc14087b907561c841cb89b3136a47624c7d13504da43724c1c99906964c6c4bd8ced072e26624bdc2cf07120dac41d87df25de0b3498d83af07564c540d98209101a52644c787a7137225ec98f898293334bcc3e7883b0fbe20c44cc95ab0de244acad995af229a09cc86255af8ed2491a895c9992b5620ec3ef88310de24bcc3e7876f050244acac795aea2574ac4354912aab572664979883b0fbe20c4166880f262a0b3c40587b9218e18c43e787cb2b2656ac05780210e6656be4dd868b225556ae97987cf0f9620ec3ef88310026010c39989bb225744ac13690c4ab27008c00a80aea18f082437e95ab04c9266641d87df1332203c31880ad10761f7c41895af13320a04167880b0f7256c424390c704e242524ccc7df107620c4ad786f105024bcc4cc95b321912666ad782cd07562664ac955b789d215b2ac9c26d2041266611d820d10761f7c41886f1059e0b3497985b3263618fc2198335066e1ee43dd88072b1e564c09e81df13324c04011844d230b06e43074999843e26641a19184ab6b060c041401b8036007498055b184da03f48105117a22e09b485255afa5e60b3c41d843d0fbe56bc41886f12b6256ce354958f0d1556c641d915304e64322ad7c80b065e453e8a7827304ee431a8a7d0a504f2453aad6c6a90d1556ae0119300a40b171c90255a990fa249aad3c1df03a9569622081e3238a06e493255a38a8a195aad0c1ed2479567e3568216a123049449249bba5621b82167c2cd104220ec98d82cf194a26ec4de937b224a18bc31586311a1e344c6808125124a568451d42cf859a208441d931b2b3e0b3c4e389c916b24dec317862b0c6235148488d39024a249452595a18586525aac4c0430429525e220843d03d20e3a9bdd2f30b5a20ec3ef8831292e203c918937a90434bcc2d6883b0fbe20c41d5931504121bf4a4b94992b121124140858f1042061421e559f859a20ec4d889af2b3e4c54a4c559f967e56761e18caeab374bcc2d985ad0fbe20ec31f80ad0c620c5ca4b5599812e4f4aac4c5ad0fbe18bc9189588ab2b4714a0f52318c5e1edc9189284ab1356540119588ab2f20ec3ef94cea30b46141a59106ab2b18bc3ef93010f6e5654404513d848e41fa892cb3f16b20b3c5a650b78566083c7fa509199aa352c1678d1284d74244135913d04ce42da135c26b04de4282889c01f02854246892911304ea4242ac4c5ad2b1e)))) (q (q (ReplayFast.packedGroup 6 0x58bc7238e61109e214c3c08e57102209e41978e38ac5f1074ae98385084218fc31d864103f203ac07e8ed9109e214caf592550ed60a9aaf5c5ff0be63b3c40882792bd5577607e81f6a92f0edca4b4f0babba58ba77cc6890d361a6434a8ef91e160114275562bac5607f2af9c41d2be5576e31f86411c9638e4724841b046e0d7471e4edd9dba3c5e07e8e4a9dbb1074aed4e35914656e4b0f80ed0555230e71a8edd1e2e3a4c7128f13021e1e6402886b90406230c11442759c72395c13a8e46ac8b09f471c8e5704de3902b21ce1b08463862b20c9a9005158fe31d8641031e040c0fc56338c0217fca4c81032c720c9cb19563d8d3e1b92b08d6111db158ee3519636ac7318ec2dd86410b52563ab1bc03d0d1558d62ff8601052e0ecab19d5c12c6309f41d955c18b7218fc2dd86412b8158be75f84231dbd586eb0d8ef4ac5b01ccb15c86b114958a631f863b0f0e214ab13c6730e4158862ff85f310225882b12c63f0c76588e3c08852ac4318fc31d884e90a318fc31d878110a1587e3be82caac3b38e471e82371c91586e20f8eeaabdf57bc704824b1ced57be12695eeac331b0475d561785421b1c3a456158d8e08ca257ce39046a093471e95f71ca503ce31e863b095e03cc2b75613889212ca75dc779248d37ee6fd8ebb1cd6093c6fc4ebb84aa09246f84dfb9d7639b41258dfaac233bac12b8f06ac17582c75d8e89048a3b2aaf9c63b0c7e57cab07c18503e958363b895beac17582c74582411dc5582e11e82571d1d582633b822f0051581e7358df904a63b2ab02c6c1046557feaff9600ac0716dc2d486c10ef612cc37256018c7618fc4278ed8abff3984741818f049638324e2c63f0c8227144e783ed132157f605a8e0eaba718fc32095d32bfa571cae1d5c317e157f6ae9863f0c822f2c67d95fb87da3392afcd5f91d7639ac11b8e88abf357e473182491d1557e611e82351cd957de36095f580ae08caaf9c84f1cc157c607b81f8abdf09646f855ed9c7a38e411c8deeabd70cbc73555e9885a10bc730559b8b7216ecacd55e7abce3a246fc82391cd5579eaf38235047e37c2af3cdf30496398aaf2cef50872392aaf1c72b1e2610e472d526f8c0217fc93755e18076021aaefd5df2bc2398c1268e8eabc3090411a8e76abbf39ac765823b1d114f96764877f1db14e2e3e493e4989318f431f863b0c8231fc5d98c492716320a934c8010f7d339e9348ce6abbb108420f8ebaabb7526472555d98e56149472d81091dfd575e3958f12abab185ca4d55d38c82574c5e4c3e707ca0f845e455d38c7e1904ae98cf107be2f5aae9c63f0c820f741f18be2aba33bac2118ed8ab9f18fc31d880110a1573672384231c91572e0fa8e6098873b442118ee8977b18fc3208c430c7e19045de8bad07da319a5dec63f0c820f7c1f08bbcab9316e431f85bb0c82106c14d8364ab8f0fbc1f58bd8ab8b013cad855c387d234aaae0c41b05060d92adfc63f0c76214a9e7c63d0c82024c9e755bd8c7619047258dfd1dbe063c0fc53cf81d24f3aaddc7550d6a1b5a673c0512b61300e31e863f0c82339c60183eb1799339e31e863f07da0fa46854c558c7a18fc6a183ef19cd310e6218bab07ce3152a4bd497142156e635d863d0c7e1bc43b48748ab67214c74155b18d720892ad5c09301a9569631d864103ea38e2acdc38306cd565e0d2861903753206293853d1901563e0ce81f4aa4306740fc54a98b8e52a29c5d38b1649526631d864103ed525e31e8641175602d4624544f816a30d2a1ecc5f18b6146462c5427844a22c636b88d311614f3e02980d4a6074c0c7718ebb049a39b29bdc5db0cb54c0e9818ecb04a239aa981c24904ae39da97fc24d04a63d82979c3370b160cd27f0d2f31fc20c6485a52f386060c047e7514d880245324a7c11d06fa253a962c5db03d64ad295ec4750a3e13f28c5c525042146262ed81ed033545360f19520a287034c99b513f858607a421d513d8f3e0bc2895c03901d250d2876d0ed1b2e147c6d74d938a62364a6cac51b0a4236526c9c5250a6e364a876c5190a56367239ac73508fa142a863c62d0986151c38c846309e512a63189426807f12a4350803f08dd31ee2e6851f0c8d026e089809b00512b762e682d292cf14943958967103216642cf8647289e13ea4b3c96712d223fc94184fb0b2e191a52fc72b255a1f24a1e4821a316450c3ad918889571bdc354872084d7010c057401b9076006c13584ab0fbe203c31895928037006c3188820933b047c9a8499b85ea0cea00dc01b104309ac255867d0cde565c39044bb897642f484382431e8512ee25d8237049e3d4225dcf750472440a00dc7df1076203431f826b0956113497985b30c1e19bc00d88310976431c1d38281104210f4197913f04e642ea25dc7df107618fc13584ab089a4bcc2d9860f101a005433e8027004619bc3e785c12636266c21f84bb07564b124cdc0a703c603f40dc843d09760eaa4ccc93d12411ce607582a084d715ac135820904160eac33f80250026008433892f30b66170441d87df0c7e1ce440787212b4a03f49624739802600844bd426b8412082c1d5867f040a0094009802100364bcc2d9883b0fbe20c498d863f1f0e1ce416484cd088207a40f181b90c1e18bc09e94970676201c135456b8026008405344aba5e6) (ReplayFast.packedGroup 6 0x2a7c1c48e350872067c03280e69c6b18f431d8f032b6e3c3a5dec6010bfe0f6c12e83b10b7216ecae98bbd1cda0d9c1b483211dc20aac12e826d04e239ec71a93cf1be13b8631f863b04da09c473d876f2b6539b613786010bfe0f6c12e83b1050e0a1471083991cd93abe31e863f0c822fc46bd80b514b539b631e863f0c7619046958bd91a46348405a8a41058e57646924e2184da09c4708964d1c41310e19383ae84eb1b34343426f84de09d473095cd083a18fc31d962304ea398420e96210c22108e72b82791c7109d620e863b0c8207dc07b80ff1dc609bcae88ee101d6590c13a8c4309ee10742118dfb24a23b9a211c63d079a2c9213ac26f1dc63c2cae88275083a58d4a90839d2c420ca47048e6d084639aa747c6010bfe398e10582090765382613682791d5d23c6381868685ab391c1398e3883ff07fc16a46b38bfe17cc408832f2b4909be359841d0c761904aee86b304ea107447880f900720b2c72584a71c723984720878104de395a478d4cb1c1223c2725c6010bfe0c846f94e099c7a37bcaf6824724a2394a478c2750d660ab41b583cd0c7e19045968b0507ce109472588d5080e48cc92188f1163537ceb1883ae98eb0f3c63a4df19be6398c73b82471be137ce7478df304763822747c23904a63a3aa65c6b304ea18042ff828304f60ec2a5dc0f929753be602b80829dbb13bc39246b39dba3be43598275083a37fc19282d90722532c0c784af895e391aa65c41d0bfe17cc78386c129962034aff54cb8bfe18fc31d85f3109e3aec4084f07abde581a6ffc6010bfe37fa77cc2750c0217fc1908dff875e0a3c1d946b39dba09d420e82f70b6e18fc31d85f30b523b64429884f1e0e1d2c006802b2aae00e402280412b4a1de4400877f09720cec16c82330d66532c77c81fd114e234c7648dff04e63b2a6ffcdff0dad3b261398ec89bff12442448dfea99739fc73b8e291ce239d42bf848918d93b7613a841d0b6e16e431f863b1dba004c00a804300823b64429884f2b4a1c443b5877910021c5c36694cb06755696ad295ea9db33b641398e82ab1f03ec0534edd9dba563c1e683cf1655563e76e8f0704ea107430085ff0b6e16ec2f9880d1cc20cc41928119075e0ecc1048097080e0a541c8818f00c65902783c41d0c7e18ec429884f18923c1cac795a584ee09cc73d558f8e3609a4139887f1ccd3c1e6248e6b2bd609b438d887f1d2d3b7620e863f0c760abc7068853109e3124af587792bbd3126190832d065e3122706ce931db208d411f824105b73a0c706963b1e0d09d620e863f0c76190476e841b05b60e140fa8274a92f0824132867d005131262ff85f310220cec38b868a84eb525c20e86410c7e3b7420d82db0c7639844278c4906ae17fc2db85b90be609d4408941924aa1dac3bc871b0e2e1c4415286cd2b26024c343954f802602ba13ac41d0c7e0b6c31d8e61109e525c197880104e9525e20e863f1dba0b6c31d8e61109e31242ff85f30f02204419796449893190431f841d1dba106c16d83850c76214cae548519c8209b471c42db883a3b74aed88512ba2573416d8c492a9e495414a82972b7e590c3c880ff292d312642895cd2bb6190431f841d1dba106c2dc85bb06ca572414e96431886526407f8c4909ee3b8676484231dc1553e42895cd083a526476e86410c7e107420d835d10a25734ae8863b0b7616a407580f7054a5484b10832b2b1d548631f863b0ed6214a16dc8512b9a5744320863f083a3b7420d960d24a20b6c92a87792b9e0cdc1ae949901d60a9216dc8512ba21074b0695cd0c8218fc76e841b0bfe17f42db85b90c7616ec2f985a92b7e1e1442788110f661a7c3dd82db0e0654841b28207045a5264372868701ee584aa90d5cd0c8218fc20e8edd083618ec2dd85a906ba0cac15293cf01d6548216dc5fd0b7216ec2f98209012e0a3c14a826506ca19cc33e82db0dca553c01c80f7007e592aaa7c5b70b7616a4031954f0965214620e8edd04fa2144ad296292c5d56964289251083a3b7413e85bb0b52587c07e80f9033e5692428c6410c7e107476e841b2b820b74145827d0506576c2db85b90d9a586caf9962510a2593e75c826d1d055896b0d820b083a17fc31d85bb0c8217cc2d49625101a0cac352964f01fa07e4165819d0e361c4401c80ab00461a1ab27c41d0b7616a40cd95a5ab4a09b472055f38b723b74320863f083a0a0c2db828b0d9a106cae082dd041609f4aed85ff0bfa17cc38195f32ca2203c3dc95bf0d0e0b1c3c5964eaca33b7431f841d04fa18ec427962eac9f008c00a84492c9713cc055562f9d7209c478755f3883a17fc2f995f2ac3710742ff85f300861a2c19486a92be72044b1094fb1935576e20e8edd0bfe17ccb0d95cd2b820a0caed8e8b00861a2c19486a9102257caaedcedd083a586cae695c107b64944aed561b883a3b8cae88ee724a237ec07b94989dcf4c0c021868b0d521ab4b104ee3883a592a745ce8b1dc639dc11b8e8e9dc709141288e629d173a2c771823b1cd93b7620e85b90b7658bcb0d8f0b1dba107cae98e4906ce03f413d82cb1d3a1e041388ee69dbb3b74785564b81fa5262b17d62f1d43592c77892551d4209b4737964d808656b2b25c27104f23a847379649812e0994b23c0430cd61a2ab17c41d0bfe18fc31d85f30842)) (q (ReplayFast.packedGroup 6 0x9b474b88c3051e57e416d82d4918703cc13781071cd609b474b809704f23b3c50489b71d1e18042ff83af0d660b7c46189c5141e26449868dfb0646273a507c63f0c82283c63349c581e6041c50489b70bfe18041d78e6b04da3a5c04b94991389283e5d683ef1865273e717826f0b6e16e42dd85f30b520c949458ed51afe15fc90984eb808a1a9c27549c581e6041c4e285bb0b52273c19181750331273e0ba89ce941303cc0838a0f1cd609b413c8e9714123b3a507c10704e609a413b8e671cf6282692a840724dd273e2dd85a92932067a4e2c63b0c8207e416a49b78c7e190420d95d30d65264631d864103ea0b52461c63f0c82273c4c883ef136d214608380f329320b52359ce6f04e63afa13acec91ce9097639b87310d0d041e10280f3020e0974190832d00861a2c335866f0d5209d416d8e4706af09dc72b42db8c7619040c795f084eb16ec3008119012e18042ff85b70b7600a413283af1bfe0a54031425d84de03cc24385ff0be61aa435686a32c422034a7d961118c9041e083868b0d521ab4b108a08820f041c023803d2c720972083c20504de03cc30085ff0b7218fc31d85bb06420cbc1d987a504ea0b6c4e295d306d208b40838357109e2824243435781e64e4435942758b7217fc19783210f4a18041d9820501e616dc31f863b0c82106c1ab810710a2213c3598c490e2e1c443bc876b002a09d2428c0f304de383463141078bfe18fc31d85f310a62034b0082691d7103ce17b863f0c761904079828305120a2c0838851058e0b0c5078e4b06420cb4197841b067e214c4614a0f90a20b0c08380f304fa58cc12e4a098d5258ba428c0f32bd203cc13e949904b9041e079827d020e10b44284107820e03cc13e95bf2c9d041e079827d020e38243c0964e820f03cc13e828b04de041c14482830c7a399c70882711cf628243c1877d1cea13dc62d8df11d1658fc12e4a098c7e18ecad9487b84da3ae2083ceb304da39f2079c10704de21ec079863d05b609fc70e8a091466283c163878314a63bb406d95bc94672824079887b05b609fc70e82811de613dc77687831e2e0b2a504c0f3020e3b7c77882791d42392c737410784de21ec0798641141e0b1c16d8a0904fe09ec70e8e8d020e2eb405a8a12941f21ec079863f0c76214c77a4a0984de21ec079863d05b6316c13d81071d1921ee07995e485b718042ff83b11d41097654f8e40820f091411b82431dde39bcb1d8dfc81e709bc30085ff0c7e0f6c07982db020e09fc504410784de18fc079863d05b635ec3208bf104ba041c52d94991471041e08380fd1c1d041e137825d01e60b6c43d863f0c7a35ec31d8d871d5e0b1c6338d8d0a4a03f471e8e51020e57b46f7824316da39241e18e4b1a5528261d88d2b07862db243dc63f0c7a35ec143828504f6385c7598eaf09ee39040848ea685b703cc16d864104de2fb216dc0f307b609bc1f682db24de349a16dc3ef07b618f430085ff0c76574c6798cf507620a0413f82db19ee0b1c51a80b50a4e387c3c58e2485b718ec1f78cf50c7a33cc39585251cb6388c77f80b5021228d2079c25d07b60b0c50480f3146e566c43d83ed07de31545198a39086610e45ed82da90f70f6c51b959b058a18f43208a0f05022f32079ca0910f609740798a3784f6283e72084391d7103ce16183db0c7e566c5078a37147e149c51c843301e610e45de40f3858a18fc13f8ea71d3a3a1c1a28c41048609146fb80f31d5528fe52783e9147d28e6afe827f1c8128de31e863f1806350a507c63f0c82305a504c63f0c82283c60b8a39141e18042ff83db076209ec13f926f058618fc50484392bfa28dc51f4a098c0217fc1ed83b104f609fc93782c314122ef65de82da9473283c30085ff07b60ec413d926f0c7a18fc5ff8d0a946f10d45ef4a0f8c0217fc1ed83b104f609fc140926f058a0b0c31e8bd107de28dc16d84391cb6283c61a8e491c7a090c11b82451bde38e4b1d8e52941f57f43958a3885b718f47128e931dd60b6ca278a0e85b7090c11b824505b52f4631e8641179b2f445ff8bcc97a319045ff95e317a12ffe51b8bbd17bf10e472483451c792ef677583451d2528de21a8a098866398243dc2c5058609741ed863d0c0217fc31d864110f649bc1d8828104fe09ec5048a3718122ffc5e7872b1d220d1477484351e2528de31e863b07de34446828a370e5602d47114a098c7a18fc31d8641181e2a046e58d17016a384c1a28e1b0866383a43dc2c307b618f431f863b0c8221ec6078a812a06372c68b80b52b360a1413d8e1690f70b141ed863d0c76190443d8bdd18122ffc1f5872b179e566c143827b1d6521ee16282c307b618f431d83ed07de291c6a48d3d19d21cac05a959b050e0a14711425d87b618f430085ff0c7e18ec12e83b1177a0b0c162839910f62f7c6a78a471a7a0fbc05a8ce9141238825efc6010bfe0f6c12e83b1177a0b0c16283990c7e2a7c21c827119d635545ef8a4e99d718042ff83db04ba0ec45de82c3058a0e6443d8a9f087209c431e8bdb1c4233ac5228a490a4a38d2675c63d016a34fc5efc53d1c692f6e1f782c507b60a34142959b18aa575c6754a9f84da09c471c964d1cad2826142959a90f70ab431e863f0c7616ec32085a917c62f7c5ed8bdd141209c4292872b0ec62504941887b2396) (q (ReplayFast.packedGroup 6 0x20a94dc841249b0ffc9ec5225a44a414291fc66b0cf61efa912cfc302d23cc2909ca29057e309a908c22b06cd251e3558045128d48163e88832a3f716a430751d58c7e028404b860f0fd20992768c79f1da1469635286a70b29302641f8c08a3471464abd517d8192486288ec097015543b635287be9e9f0e3ca564f4b912e527a7a0d12304e6427a78bc7df101d3c4e2aa873d27f93c3e04e82a89caf395c28880d100513c2e1fc91f09e070c648044eff8f863f9a77ac83f26251cce39994b49a170ffc6854ef38b5a48fa778c3f9087d3bbe162843a9ddb0ffc98e4eeb858a1102774c3f9285939ae2a68e6a9dcf100c21e4ee38a3235d2770c4b7288a12d276fc5ad28593b7606482a89dab015c0434ed18d5a1f02765c50f0a2611dc2b846fb8c1e1bec7654ecf8c7e1fac91283b09d971d1c2664ec9a51617549ee4ec3841e402275fc20506693ae62958a648b1b20442ea858c99e31ab44084be3a44206625ebc3e307be33c25e4cbc917ae2f8a759c407278123e647c89409d5f42b4136911c9d570994335821a9d4f112c2bb85c29d431c2c3b14e979d2e14645b74e9d8c7e15d431787df23893a5e28b852b170d3a4e749916d0ef645ca749c7850efe459a73dc287050620d2060c0c1045639ea748c27d04f60d9a747c2df02313a3633586730dc904660a981189d17429c13c91589d13169c2da819a9d0f16b4a324e7daa9a085c35688089cf711ec0314bd787be2f5a73bc4b909661a844a34e7180a600e40434e6f881e23b499394769cdb44c41cd917c94e714d4298851b14e539ae39e94729ccf0cf419a879f05e9395e0668f409ca7055c03d81989c971034a9f4e498192153e2a7940a87bb0f841ee8b509c83058420981d89c7b16ac32c4e398e56146c3b14e358c3653e2717c679040e082433f874905452f5e1ee83e117ad389630c94be904348444104e2390865092484c5c91211124e2e484929c43081cb044e1f87ca571a70ecd9321d936562928d949c371a7c4314e19807656d270bc25125fd384e30992049c231f647c24e0f8d7656ba706c6292b4538260aa95a684d7025c1354e07807a08526ffc38323f537f60b0943e9bf71024a4e4d0582aa34124dbc5d3136d37e62ed95a09bef079c94d4df18666541a6f7c5d5269d372e3f292ee9b1b0b849494d87870e05648c444cb8fb20f9c703447f8a22143c23f84ca9a23191429b8921127a1d9a685c83f087934160ef92ba8e671f3c3e592990e6620c267bc575249923de25f8f4e820f041c19e44d98a66136447b94a899eb06cc32087e50c62183a679c1b303a533ae423958c9933100c00d4c7b858610ea62ac3f5087531261c4843a98830fec1544c3b8ba6189c9424c33889a112c2a980c90a1930262018442947f156c51f4c0388921a0433785d70b1e4a1409b87c097ff184c63d4751a34645743a891a497bf0c4c7f382fb1fa128ce306880e8c9b3d2c519864d210e092c7a84bdbaa7a481a5e8c3ed179b206c0e0c5a303812ef600a8023014e02bc0a2c56102890e8e1d1860e976f1f944074a0f8fa2283a54fc547028b1124226814491ef23dc4904a3f8892112c51cc081146f17742594a35889a112ca534a339e963da4855823921f5283e0ac85c2941305841b349cf812e0992477c52126ee23bc3b349b78c4e163a37cc6bb0df21a1a4c8c7090ec5230e2f185ef256d09be19e86a5020f0cd43cf87be803b03cc00e82db0bfa12bc359826f087a10ec92a926f012e041c17b8991136e230c4e78723100227124e7ce6b05b618f431d84cf09d213bc13a8ec30d3600dc0fe88a511ce4754229852118fd26de079801d020e0b6c2fe9255095e49bc137843b087a264437b80970b6e16a43bc877f108a4f9476589cf09de12c44db8ec2939f1c9435289c585ae0cf24c8c27305b617f425786b30dee18f431f89c51186264473e95b90e9239dc334875f0e4213a413a49c585b617f437b87790efe211413a89c50d4e3b724e2ce770b6e16a42588e71136f1224639499185b618f431d88c30eae09d407f95b6918718fc3208c3b176e0fbc64c45fd8bfa09a41398e668bfb39ac1368e96895f0fd492a426f84de03cc76c426f803a03cc21b82d4820f007407981072bf2579c1c1826f086e12ba137c0f31c1a041e00e80f305b6041c1c18dfb26060fec9e795b924de4954153410781e60b6c13785fd1e0e1b04119810710a3003400b80aa8bfb0074079803900ae57dc0418389260509be07982db003a16dc2d4826f0bfa00e407d80572bee08cc98186690ce61b1c1c48089096213bc3908725108a1e522fec0f31e0e1b04119805b02161dec92342db85b609cc13c8ece85b739ac13b8e7a84df03cc00e85fd0be603dc07f8f071bf61b0421b8233001a005c057810709e61a8437087930526382474141078d821a7492384ef2c0500760798107141226dc74782db04de214416a80f72bce3c1c6ff86c104d209cc13b82e10466399c73d801d04c64daa137c26f18c50b6e079826f020e0bdc31e863f1cd609b413c8e971d9e230c1478295052e3a2470c8ed10d72014416d8df92bce00bc6338c5b044a1cac27b88ab18c209d4450877b03fa1a3c76542db81e609bc0838e6b04da3a5c46182971da20a5470c863d0c820b6c5d68c5b016a13dc50980fb04e90b6e07981071cd6) (ReplayFast.packedGroup 6 0x5ade3a187e52b460b84a0d542982a25ada98ec0b50a4e5b2c16985e50bc2165c0e19429263924062cd8900ada317943254901816a240410856cf8e8e5b12636d2fb18d95b3629393e095bb14e456e56cb8a4e192c9f0891aad9311e42584e138242384ab63c7190f2d5b162079476903f48cc921881d103e17bc0e0493f8e525a322cec3e711aa236449f9243250653d42ce4d118da23442636c91b0c95286e50d806b18d95b0e955816cad835b04219843721655b06861843921455afe18887f8868f0b9c1a3553b8fca54eab5ecdeb075a346ab5dca2100d631cab5cc57b0af20bc2b37c373084935d68fb828d2cf13586b378d751ac159be29b966ead6b01a4b5a54cf8a7a471a9cfc83f299d230e941889b2a9217949cf43ad8b9e05241f787c9297e230c2f283acad6f1f241d6546fa8de25a2b5ac37702e55ace35584f2a7c323ec91980b5038a070c2d093e0aca31f4420a96512be55ac613990d8ad5f3a343c856ada30e123c8c846c38d861f52b55d60505515aa62de8510ad471b74b5156a780864472a9ec5dd2a7a0672b52c5af06d15a8e36d8686ad43055c0ce541da83a1ecc34387b9283952e62bb94b8ad3f0ad407154b7a96e0cd2b4ec53d05a5529ea53891aad372944b4cc5271ab5294e29c851f14a55a5e38d855909e55a562bc87c4ad270b9408c569184563aca75fc20b1d7d5a3e03d9208ad1b03242a494bd8986143a440c88111c916063098580a65f130ca5e44c98aea18f426185470e6a13228c9c63d265d1196232858ea253464c13891289cd7130c735568b8c7a130c2a3873523d61c6438992daa89302d4a245689915249cc944568789d213842855685a32609e48615683845a0aa2b40c6d708a659fe470892ca88f02d4a23567d85723a82a23d4470b4213fa3b3c2b90ecd59ee3a396798986150ca3955c9881e552a863c63d0e6a4b6a264d0c72b9111de2a384c30e6a18f423b84c925b61c6422d91eaa5b71a1c90792daacef12fca26c0b52899560e44c923311fe246cac1567581fe03f43cb5673901e203438b87c4ace31b6c25a4c1f87a6307a6bac5371ae93e067c090d3047244228fec61923fa565ab37c5251ab559b62da815725a506860d081c69cef535c37040498b7e39dc02484b29dc714c477154518b5a5142b03ce052c0d59ae2038f668b0b047c2c256698786348ab33c013004a04ea8f1c3ef23c559968e280aeacc74a2c2ca85d5091935d628f8d74a8cb0acca325661a05a09c483c565fa01208d480c565d822a011c0a1565b8902018ab2bc6312cad4f9e2c793e7251559663bf810aacaf1c6c8f656559e6a402411c90189d1f04b47475151a2a6209c8a856538bba555ab28c20b040e0da25ebc3e717ad1d964cc8764ac9f18ac42185690cb9592e3dd925cac8b1ec4a2d5643847e5712060c07902c60302b20d05d08424102b1fc20b04120eaab1cc7b12be54cce3dd93329d9318bc764563585b20ceaa2ec0c928b958ce2fc882eac63030c70240bd817a042a24ac4750a2e1252b17c40f23e158a602d8232ac4b098415556238d4e1a949425621808204f2480c901113a06fab0dc8a906624a22966c5492599584e339871e9a5b34b429b851f1a7d34b669685251a61584633f871ea56f185c95b53d587064f52b06c05300513a3e0da8e8eac13157c3935607a82a00a2ad3d5a70385580e13183aaac0319bc01453278fa2105499344638f7a118c2ca55ff8f6a1e924f6c7eb13d957f6314855d0cb1233e1c288ceabf7102c16c947724ee0da2afcd1c509994f4628b93d0abe749ecadb55f188b2175492c8079096538f631485451c7a1f1aaf7c5650e4d57b62ed8658abd7118c61d55e98d0e1c4caf3c4c504c61c0a576c7c30c1217e4a3e84630d4a13ca56cc6170c9127b639d95b693d727ac294853b15b127ae4f5852113d927c656f8aed0a4627c2af2c7472b6d49d62c792752515578e8208f3504964022aedc76b28ed57661f795fa88f7055c23d55d7ab96183a9e1c7d32785571e05a84bf2b8d574e910819caba31f44205947688d31a9c23455cf8f721ecc343490f897a243aae6c2b71d41571e0e294292b8d572e3f58ecf07621c0426644d58a3a1352ae4d20f0c1d571e28e84fca963103ca58525d8ba6497292cc44b24b1570643980e2ab7b1a9c34e84b0ab73235c21255b78fa2105441a4e5788ee395aadac83d296956ce29a95af8e16135aad3d23501c556963e884151065568e3dc87b324f54c9e41793271069568624086ccab371edc38b8810a8ff19a4a3f557b86324302a90c85d0465544e33786770dc13a9e33b86810faa3a9aa83c66f0cee1b7aa81c6710cf21b82a7dc15906cd53e61b3835f0f9a0bca4f7caab00da27baa65c3f51591529e921881ea8ab012ca2a549f80d63cd22f8c85f0be152768ec8468a9330acc81d52498cd64922a32c70b0ecd2c7658e8336a89f100c42554458cd619b43f8543f822a0bcaa12d0c304da44a267bd17104e6438223dc47b19ed502e33695129a2f1bdc132434784160b941a34ce999d20fb41f48d1699d3353c1f78ce8a7cb20ec78b4ec98f763b2276fc84107f23b7c32d4ef190823bc29eac44508760ffc42544a389464f529eec11506460bc29ecc115075d4f3e2d685af06c54dae3ce87f0a69f19ac33d87c0a63b02d427e52ff80a6))))) (q (q (q (ReplayFast.packedGroup 6 0x5d56317860e89970694265575382aa5d46206940ea6fb0ac49be574f87560ec40da913cae9b0f6c89f574ba8da192aba4c0c51c9556e644495b8ae8f0b0c22052b7835a4adaaf8c0a50ab622a4a3d81132da2028caf893389cef1a8c73b44a18b8612840cf57458416081c1af55f38d1a57caba1c1b30fd610441d857418b6e16ac2df85b129ae12843714f81ae8242141238f80ae8308341298f80ab8f0f9c0a495c6ae7f18b422c84f2ae57106406988350c12183428985bf03b54e569ca864898c30b641f993c12e560eaa1a4c0a10dee0d24132446d8f7618bc423964b240230ec405880d02721a9c27187e308da4be439043b5841608241da4a578af20bca474c0572bc121b64368c610572284a436c2b10566295a038c8e910da01c2507c63f141d5cf63d48c9aabf357e430756138cd2584ab9dd23f28015ce61038209054959b60a9966c8df718fc41186faae6f126c373573580220bd2abdc3f707fa0bd27f3cfe7063a55ea85ac31b21695cce1828e50a38304548e083f305e55cc61fc801aa9cf1c5ca7353a983ba4ea2b97c1e12e315cb60c9817f0b8554ce0f3953286c310d41b0572b84f610eab94c5310c955c9e7cc83b2ae4b2124a8a4eeb88023baaa78c84929e1026e0b083fb03be382421d81d901360a142d68366ae473f4c0c18f48adbb1514a5e5417853e4cda449d6dd1235167646a859d1126490c2cc9416ae43055c03d9206ad6716d42bd860303b613cc022945e9c47157438d88430c56203c4058e230c125acab8fc7190d0d40c691093e69f8b0584491c1d51246076a7ccc3f504c92b6e56d9031087609a413b901f095e414256dcadb1ff209e41369051203e09fc7cc827b05020b0c8079053015a129c27484e1007241342878f2b01b613dc11c8a1895b7010c34586a920a209c480f82c3094d29868d28595251613bc2ea943891e315dc2bc86030c0a23c250dca1b1f7e0c447e24a1b861e0c7482a49ef93de286c037806914c127be4f78adaae3b1a84237571b89a2122c22957198bb6197ab8bc77d09de492ab8ac3a724c515063a784f70a815c4e3c4849d0dcd5c462d783592e195c3e08080aca0430e5c1cd9020ae1b0184119805f0b855c2e3be924699cf339c0fe5709814e02540e957079abe148c6b950b9802e003c0434fe3a1720c6418d83011fc542e6b838303063a42e2b83cfcd060a3f4245dc017001e020a3d0c79b0f420cea438c039094d080e3cc8202816f02dc43888baae0b003c34557038d1e07f2abbc23703f944aeabb912b09655c0616481e911b95bfe35086e4adfb07ac9bd52f18ba24bc2b7dc5dd24b200a403d84b2adf3101400d56f7835e074a956c0b5288e57024b0c961255959de0f6937aaca723ec91981a52ced51ee04085dd0c5a1164454855b2ca612cc09780a324b1204e0cd947b032d1eb63be86e68253043c2bf87990252204c3d648818252220422b56f58472092c8804fe59fca3f4c18190ba9fcb0c641808fe4ade70cac8e04a658ebe12445324e53801a00640a18e52ade3044c0dc53f18e565b726ddc1a527e2192a1e0c3c116b1189631186251b755bbe6ef8b9907ae3352acbc6192b2e223c48e864aaddb079490f56eb8a6613eca36d5a901c55136a26946caa7310440d9942d23e21704a9c56e9967e101400d83c719bd026e0cf819b00a600ec04d5601840a580410d56e78af615d40a15585ab0a45b43a99164ab0b1d5c3aa91a888870a14221551b82aa077ca8d4be38bae04d45f1532582aa55120e3c1ad02a20fa40e348098c5e56149928808adcb1a340ff96e388a6238445556e1831e020a22ac69b1142238422a81fcabaf1fac31f95d69e1f3c3c13251e783661fac8f356df8baa555a8bdc6ff04c9394672890b9061a45ea728c2f906024302727ce4f1ca2183a6cec5271b395b7647d924304215b6e1fe9567870610fa946c5d70c5a559c94656d98dee1bcc1d856d7865e5412044c05701115b5685190bd04824202a36cff51ff2095c8004fcf9f9e0c2c860544da89a0934124904ea89b40e41289030a44f401c7db857f1ff924de42e948290af1f7c31588391019049e42b81268bc323ec919944c8b2f150c91344fb8c2a14cc32542d3926e250447d92830c960b4c2f0859709f518d631a861528d95b46089813a8bd7156422e84f30ef200e425a459f8fa220d2108c4ff0422167c2f554b58d3a1b92480c73d2d19168e42495168b430e1c9884501907e52d20e2c527288e246cb688900838707140e185a10b4617b42f7850125ea140ab49c011001a0bc433a823288ab048422a55f3891e114a7f3cfe706363f3aa80c451206952de08f95009af752dc19c4d43908210fa695d2992be50f7e69583ed07be35ea695cd2107ce350a692cd2b0e563492a23c8fb2466511aac1c8992b0623fc2cb84fe9203192c16985e112014c7630b864a97af149c9f0891b26392f265eb8bc8a73f100c9cf550b836a5a4a2c0c5c70b01516e3e6945a9c6b172471a4e7181d239c2729c5dd1ca5386e3b88e1a8933174424c43178aea0c5aa40d50b2901132e30b84ca9b3b14f429c8d9ca96b100c9cf873b058a52d43f487930e324c02a1dc08b0009125e15f86d101ca125c059943a988b01a4622543b88e6167ca1d851297a306b492192330fba2f42b69d44b1a395b2e1f3872b103d) (ReplayFast.packedGroup 6 0x1864323891b24660f2c4e683f9003627841eb89b1071244fa1e5c67d0d0219dc33791d1137a4d041e591d2aa0f274cbd89593258a276c51f89d10a3e19dc33789a90dca5f1c00a866f0ac20b1c345903720ce09347ff506393c627444e984490cfa19dc4ee95070e921cac8319071091e3ccabe3c9e313a619f433b89dd0e921cac3689070af8b21242b49718ad6b5cc4ac15533836654caac1c3d913c10f461e889cca88f18640d28527016a560ca2396b4af8727341e68988af830f0c4c455138bba112422595130961494e31f92529bfb37f414f81d8af7f0e0c21e5253adf2494abdec6e50f1d5ed63178449002a009cbda858eaf770e1cbdcc3fb227d5ba61c483bf2dd15ede2028e08ab6b16b420195b4a23f21249bd4d0b8706342a84ed11f04e6427288cd11904e6425abdad2850f7604ea929c7df24a55ece0f29516af630054bd7c023014d5eb620c80c5054d5eae2bb844b0bae283a7e7c1e52c110c4e2b481e50e4d0c264db8df118750bfe810904485fb0bf418982ff06123f3a8d1c91b23453fa608f8fe8a16b08cc1504e519ca242d41888e50af5308cc155546fa8de4e32984c1e92611257e28f895eaf0b100470457738fba1cac40e4bdf8fca2f7a860c5d70b1d2f7e32081b329710c1e2eb978485fb0c4c5ef82fd060e4302497c92f2ee539060f18e40912b069444a9484af4b18142ff85c2a8db51b43234a338bf628ca468c7e52f49002e00588d0af4f02d44399358af4b4c5440757a38c5e4a12bd0c6290cad5e7e07f80acaf3b18ac32b579b90b24a1a9c2c4bd0e523b2a71ac137115105c62e481711c69125623a8451097e12549c284fca62f04dc98b579995b216649f542cf865e0b3c3454219a6e60862aa2c1e30c820314ba4914d2a8a0b0cbcc8607036216bc2e0970d0ce61b1c13282a6af33078c0629749229a0b0c15082a903624f4abcbc24922015e563189192912714943958892af270794ba45759aeb216bc95d55b9829601ac2e883752b7205ca78bc8391e2d12e625c84b508ba4962bc8c0d327ed5e3e4218e02a82314bc228941100095e3611b9144a8331ecca0c578b850a0d9abc4c60b09e55e1e3e682e706c55e1609b8592a74b0e1c2eb82d9275a04dc9d2858eaf070fcc89f5781870e44fabbfc38728e949de1fc95d105b20e0c93b93c0aefb05540ee92a0a4f3114493c534d87ca4bec1ba934c91bb23cc26b4049abde4ebc2ed85652a3223740408435033e01240cb55c7818a074a0e1c72b113202d40e152e383664b8c20885c123ce075a94ac041252a04f2630c38318c10d861fd838305b20eac1b0843aa587174496152f188ea571a902c417240923f605a852308ea052447e92f0acef18a4b3b4937aae65412499c933126d5dee06b80aca9cb18c4a7256f38f3e5bcabbcd01304a23fc2bbbcf73054d26d64da82f5067a004434552f7a5ee410aaf9c6750fa60bcc1b1530b83d24c2aac3c08126225c840cb81532b0d221e44392ea8e5b00c4af947038e5a1c0ab63c6dd2d8d5c06881824d21e55ad60df891b2cdf166c32354b7834a172ca5b551d8b9e052cb5a44c98c5a1322983c5672e0149b6162951ca4a7008c01381b9297115362a69472921301bc08f8908a48319d437245a580de1692815c4290035408e29991c69e3f5534acf880a82e33c7c0b8500bab3e012c10a4fb983d65c624a6c5632401251634e87690e3d1b4e34684890ea6114cb3f86d28947139425148e7808a49b205bc09109ee02dc10048818b860d6ca9041298d6a1b5cb37892a80e30134018869309165c6c06d8070821f15fc349810f02521c3444048e58bae4a1245ec0f900ae52ec119808702b24c1a458c247201d1ebe07c80ac8407091c10147ab807203e4a3c400384e2000a101c6b7091e00c434996e503fe1c2c4584003aeee3fcc45e848511ca408c001901f00861ebc10a832d1f71000ebbb8ff3117a121447290230d261844815804324a20c443fb868b042a409c33487af1f720c9c80e87990f5625144a688b510ce239c920900b24a6114c001803104063c9c19f95f4a4a7239481182772036133c268970f20491ebe01a87ae91cb5ddc91c8ff2917b5ddc7f988bd24a2409a45ed7791e4e5ddc7f992392046123c45e8047042a0cb480f825b18e522f6bbc8f272eee3fcc91c9023091e00c47dc87afa472408c34980430c22085481582f70afe494c47288bd0f5d5de6bbc827720355de6bbb8ff3007a03e485c80a6aeef1c14497408380aa0604041542784761adc0289426aeeb133c22948cd81262332bb9cff304e2400abb8c57f20c120b6145882c925f09e4136902888ab24b4497845510d601d2bb7c18907255db6197954cacdf22d40ff55758cf61c92095c57f006a043c3cc830b0255497615d966e92d7517c49a48ffa472164a44ec13724b9226644e896b113223fc05a82118e5608422a5c5d90a965334a394ef183da0e24778481f87ce207c9a654318b3205ca025c04b2ae937f66fe860d286139060628e40aed707ec0fb8155281d4de68a2937920715da61c387d106cd13fe23a852309fd224e44994a899a7184c30b8cd2a8331f84a0c576781d60a9abb2c3e726dd5d8e0f1843aaec306cc30745858c3e1612bafc61f023e06eabaec8470cb95d6e08a83aaaeb3079c91e57578a46501a26ac62309a9)) (q (ReplayFast.packedGroup 6 0x40c75b831f0d2a1a6417d80f900720b2c3d587751c2a3ac401f821f0cc2339c742410384463adc18f86950f4e0bec30285f502063aa412988111bea1e0407c82ca82073adc18f82fb0c0a16cc3c38853059639ec742823901f237d201fc03f1d36015c08182fa8447088c8de4103820638fa111c2fb063e088c75b46d98d6e1ad474282871d611b562479252863f0bec01f831f1d351a568de82fb0d2a3ad48de85751d6e2004b9d431f886638fa10fc2f7063e087c715403f807e0bea20fc6d70f160f7e2488ea4807f00fcb6a8e3e807f00fc74282831d3e107c3038605076216d414281db1c2a16c430182870a263ac42d98e7b0daa0f7c5d68be717e209443958ea91d6e1e1c5f543df87be0fb471f84f7016a3a940848a5a8dab34845ec8d25016a0b1c52046958f023ada251c04d01b201ca113c48f18e5087e02096e6807f0c342ba8227043e00fc14482fa807f00fc17dc2731d2900fe11b82fb007e3a8c01b8e1519ce3ac4145821e88d715d42bd803b2c8900fe45388d3114a21ac11b8575008a11ac75286951d5200fcb8e8df5090a00bc02780752212059c8d98e2a88d701142ba84a309ca3aa423586b7090a1b6234ac57509d63ab435b87590da90bee4418575044d087e2ba821f044f1a6c34a8ea309d63ab210fc227115622842d9836b0b6a087c1b382fb110755dc0158661805e00cc6fa8e2b2d9638fa113c5b306d616d410f836705f63a7c1a282370aea220c433889f2dc24f341138ea90cc255dc01b802f1d4600fc6fa56e1846e15d4000804f2aee5c0c6fa869b1d5200fc75142fb85ee0becb5c8e9891073a7c1a285b306d616d410f8367046e181c30285790af60c341d882f51d32220c1cb866505a15b5621c8eb6ac1b00e42bb857b01265832b65c5750af659160c1813ca3f746f473c82711cc946f613c826d1d5946ce2ba857b2c4115062d391fa89a3036c2688540a22312346f892849b2f14e429e8d969fcf44448de82471f21142631e85b10a12183a7e8d18d062246ca728d1a303ed240eb998e5091c71a7c3e243a59fce0c3c18683111fa10e8e1d283a28a83591424588e312061502b5ac1150279524e0d99492ad2f0ae4071459d87ce1672ae4c5c12e2155e63f595c894cb037c53251e78822479a51ac1e32af1140651a8500a4a700c4b724dbb8c3236ea4eec5c713b91a5eb98925282571a5c09547038fd21c0a811c615204559f6422926cacd70564bb456458d265c6a081c1032dc157ee0f39758928b1bc44a245858b961612312c6190c49522e3f6948a986730cc0134a35946a009a54fca9f004d5076318941c8b1b18bc2c655cb8bee572aa24c5292891136630a84d8abb314d4b3e49f193d627c2acdc7d12bf53b3e0db8ece9d2f190c74b558f8c625a5aaacc5cf02dd522e3e69644a8b71f4cb3552f58c5e566a40cc3e72bb113fe40c92f509fd47961168366a30700e4a3c51798fda516a8bbc039012e563a884c16900e9440e023832d042943e602284eb09de5564a4444658c5a1192879d48b22ed3dd67ba90f32152090486950f3847608d48ae4f75a21243e412690849ea345e41a591829e9b3dd47a691e504ae09547a84f4d9eea3d34879825922053dd6b5a96cb047e09047ba56cbad6a3d841239144ad6b08f412282431ed1421e84396b52daa08f412290aaa10f421cb80824904a243ea843d08120fe095c84356b5846a08ecbc655939ef208e486141d58c82183c2da81d494eb146453a55078412003c011809d241553e610b82150cd6003c1324e8d9d1a1e3a1c0c5dd00fe0662110c221070153160b094f89f4341ec7d084f720d94ede33693b6a90b1d1cb9553ef828600a40ab8952a7a31d1c2cf41238c3e048c0dd53c9887610fc164884aa6ef0e2400a86810cde4eb416c8c030f7e1a2c19b51d387ea5d1a8e8c3f5227d47363df8336a34718ac32e979d20c7176c0f84f83870610ea725d2850666163a51fc327065216524f0c13b0b29277608f93ee93b30e1475949d38b82248a4e8c2d9070635ea4d8c281087926a61c494ac92630bc498a489983de54620e1c5290385224629488988cfb000c81d44cb84ae094479d43d18b9a4f4447d91a281c3249c43e80e087975dac725436187b652120a2c6d126ed009ebe0844d0aee2724bd89593004e265467a89e1131205140f183d0828b5f044e48027132a5d24bd840279312132c1e5897d0292564cbd88015004e06940a289db0abe4ad4b0493af0b8a276409e89d1023e24c4baf8fc11122122ca624145ab265ec4be089c913520d840a2958286c30f2c4be89e32eca273430c85cf09960524ac997b12f8227244e9867d0d0219dc33789dd0e921494395907b279252fc835891f137a156c444836120c6474c0328f8293535ad44d444cb879606f4bd897c11392262426589b12d6a07d2265d7b10996276c4d8c1ef13530f344e644cb879625f430c84cb2466246caa444cbab060f2c0de864303ea5ec44e9897d058605240d289e3239a26f4ac997c11392005433e86770cde54ec07b89dd0e921cac4d486e10d16253c15989b122d242bc1c18e168797564cbd897c11392274c9628a3f13b627442e6851f23a207a44e689890c32191c48d92330796278cb6584cb13ba05144f051d1af822724bd89593258a276c4e98a3f13a2147c2e695071312) (q (ReplayFast.packedGroup 6 0x1edc3d887e301fe2ef4b3a87930d761be4372880911524dea07ad4c923960d6c97b884501ea202c9cc87a70f3e04fca1740f5a396530c42283fb06b6501409f81ef25ee0b241ac80f5281a45e417387a7285f50bc7f28cd113ba2ae2a17c13f1fca2cfaa06d1cb25ee0b240f794c307f6501492a835881eb0824388871707f60b2407a8d1700464e4412e8f0f845a3c3a9ccc8452732202aa02c2c9108a50121add1cb03de530c1c1835aa80b3e1ca34871b0fc24ac43e2880a86b72e641e98cd486b31c5c2fe80f701d603fc5de84eb26f60a9c15087690e7a09741ad8359096a15e4a025253812a494c0dc54058bbe24ca07ac71707f658fc3f294c307060b244229673262a0d449f580f527fb1cf4013825c81eb1e5407a82a8a7d70b243b493cd81d60aa29ccd67525621f1209ec013004a04f475f4887834a0524443975ea6f70084aa752f7a9924bda9aacb990786352a4a8c55512a1384e5578c2b191e384c64352ff8d820aa297bc8451e3d49a630487352735472e1fd91caa4cb007c929c011015d202609f96671011482e2ba9754a3970b244228440a37b1b943ca42e98d061f3401482e90f494516b2f9040a22715542864809a7362022884c097292d42f60019050a14b517c9055049841e0acc85150458bae3efa133c0032052099c81d5043807202ba814c0032051099e1339002a0430eb4617501d8072460cb844ff7908e545a7dfc62f10d224dcbd14fbd8c5e16527dbc159033a16b41b14f97822e06e278cc71b01593c26008811724c93ade3f0935522f53ad642e94d7210d3ac600f8011014d3ab600791129d53060c01d813a9d4b18c40564ea38cd619b474fd35504c93a6e12790a49d33078cb784e958b6a16cc1b14e89a0de4184244906892ab19a44aa434386864112742c32f2b3d39961fc86e110c61f3ca3b47438e861f3cb624e3f87fe59aa715ce2b2ef2403a715ce2b209e08dc8004e2b847609147fc4e158a7a52bc8e54dfd8fa205846fe83669beb06cc1d8421b860a086c18d927318f1086e10d8305860a0be46fa830d06223fdc6f89048860b410c97b8303060a3efc6f890549beb410c1878fbc98f331e47fc83191f7d31e6186830f1f6d0c6e63c831b06223fe263cd055061a401a10ec21d143e14c450b421d8a7a14cc63c421b8436087450d421b808e50fc336821a85ff0bfc81083992039351e1c4808a9a4b07a403e81969907055cb474c3585b208ac1af4bf18fca581a43cc2e10f4921be437824f04aa42aa437d145049642f2281cc51078e2ca20d0c50b0a1a1ca405981a10a05216e2619398817302e442d886e81c30384a5441bf90e621e491989212cde06fa5f5c1ef2c112f9eab9821497b3490c9419798975b1d3c3ab903a95eb04fcb5a833695d72bac52b4af1a38a0b5a575c37f06e62b02555c4112925037e55580dd01be3c62555cf2901b63e5a52dc727086e480252bcaaf18c60dd461e4a41906a1dd44174a3d8cd2589a4f7c6a30dc123c63de928a91a7154c9fe47e78fce1fa493d955291570ddc68c48a7874a50fc481489f840e08241514773801a50ba330c7730cc20f1c44f48a5801e5032450c15912660da244fc7eb195e19841eb877291070484a9a4773967e19843f583c08cc319843ef8ba28db31a8434f92848d9f171c6ec4695877e2932330c6950cc11a6668c853d14791a563ef87eb077e355a332c011010d16860f481590b4119863ef8cde894b07849bd441f82c203140ed43df8af6295a0e0c1c127d50e5e2069460863f0c44187891885f70e140ce42d18af215d4934425f867a20041374229909a212c21b93ae844f063c0454223894a50120a0cc3519060fbc5d9412b9c623c242bf8ef682071bc401fc6a510021c7a003c25f05a2001c3328228805b00b474a803f1cca593408140f181e24bfa081c2771d5900b601f8e650c2204ac75a802d007e39940238df50b62169c91c91030d163a8c74d86a31d5212dc12d8226805b00fc732802d24a23aa2016ce2b007e39940818e9b24723a8c2bf812b1bea00b40a081670086593410a8ead05ee0c840878e98828316c42d3812b0d9e12dc6fa857513de03f471f4103825638ac2da85a706d606740958df502d200fc73282050c0a180c2ba85b10b6648e4751857f1556090c12d8e851d521a8c14286c1050e39ec0818eb10a262bd4578872b15d504ae01f8e65040a58340958e9b007e399430386050bea05046f88eb52c6e381cb1d86690d520c9c75488111d5a3a641d987f71936355c12283b7072e3a146c78e9f00ae0fec11941419c5638540958e9b007e399430386030aea16c42da96372c7648e43568ea91d463ad42bf8c87048a3a1414394bb0a263a241418dc301ee076c53c80b5180d04ae01f8e65007a181c30285750bea5b5c75a81411c5658dc70392390d520c847518ead10223a641d9857f0fee04ac1e18d46828300f42ba857b065a06240a0421f8d1e08ec35b86d682071df43b988f0807f0c7c17d803f05963adc17d8781237900fe17d803f0bea169c08080fd0cb100fe75b8103007e37d4017831f0d2a1a6417d821f03fa227c45288a7116a21ac46982231d0a198475482850db2385402683df05961d2c20f43df81ae04041ef80728cc318142d987871cf6214a111c04f03fe3aa43c386e70596121406b8072807f) (ReplayFast.packedGroup 6 0x3bba7c1c3fd1f0556661fe97beaaef2104ada8e02aae70f0c5c844ff8e5613fa63dc3fb18f55556200843aaaa7133c2cd8dd0aa9f0f5c6e9533f971e079c587459b83ae2e422cccbd112365a742cd8599267d53ae30c94eaaa5f19849cf552381021b8aa82c3872985075e1e18b9103ae3512a57c249210d4c8e2038e8f05b24c8aa20c2b92e95462e389971e8d9f1f9420382d928b60eac131941c83af462c0eb8db50d9e0e1c1f9974502b25104a5782d91d1e49c461a937729730d8c13087cd005204cc4e854afa8825492a34c3872f0551061c383f32e8a05643f2949705b24f049ae9271266a516c305826305260a44a0e8ccf8a26009a63ec3d7199d1b3e68286cf180e343c0a883f518fa0e2489f8a7928d2375c6ed853d1b7602cc05a8dc31917130c3a394412d8931f66688ddb1932548a367cd05180e18640d28c7d0d9e343a642c84b08791b3ea5f92a90d9d31f6a9d8d0f0c321f24a5f94a50b9a375c394872b1b4659e46e141d79722075c8c5421187ae33420ebd48915e6075c6da94af1a8a0ff40b0931b0c621f94a9d8bdf03663dc499b8dfb2c7e0ebc1d881e301660b9c53c94b9087210dc7ac891b11f6490c8a1829106ce1f4c8ed92d910221ab434f908718fa322c6428c81042152e63f28631254a43ac3e254af9a8a190ca4b83f32c7e1f9416c8c61070649c41af81f304c608b4149941d2d1a009aa4bc3d319a1075e0eb9492a707028c9c15493a9122e42a46c5bf281d52261ec8dd8a8d352cc6ed41d783ae50de5c8918b879a35fa0ebcd45286e3fac3f28db50c6254ec57981d71722343c7ac891f1112078c53c951d190d075e1fb81b303ae075425e84c317223d6448d88fb0166375c6e1872b231550de7f58af326fb343c1d68c06956b0f4c55a4febae62376a04dc38701353f467e8918d061a0c3c86c8df11fd54b96493887d26f933ae0f292e50ad217ec32f85af2b8d2fae39e854a918b3e141ba88c4934718acbae448d83de57bc2e9862717d633ac24689a299d70b0c31385d32aae07bc5f5862725c233ac3918beb10fe1be2246c48d1c954446499885d0fa9232e3ec87c902a20fbc7be896312ca256446587f92d7e54ba700c3ed2ee505162e8806f0289268eab991112a0a598a4d0c209041638024b6c205040e12d4326896d134214e44d1542f936e139490053e78c820bc417696b90f465d829dac2f11fc54e668438f4d007a53f29cac03902154c1e2069306a617030c26193eaa60f1cf4aad437b86f60de455752e98b9e4e52958c0270c7a52e20bdc17b00460b2442281e925d2553422084af1d5d44667e5831d2161426e2ba95572cc9202688c826d2135099e3cd87d482f70b24011884503d24ba4405959f059221140bd878f004607a422082970df105ee422880b1012008c98581e90592099c97492b1276a1b94a8486bf0c5e175c40797a502f655549f3480984ce0b24422856128d21c6c4049306a6a7585415052418cda4902983c6310dca5bfc34f935284cf008c16481e9260e211497485672d8e085c9cc871b04cd4c1e9838023908a008c021940d29ce1a2aa06d4fd2a0a202aa02c23327d7003400b80aea5ef09b480d525384da3d5a18cc26d04e60c647ea43b38fca0eca8c0c327043109268c082492bee494c8a48235220d494e11b9796a303430c8598255047a3d24afb908ca2f3092486190b304aa3d22124d1791ef209247b75179849e523284dd11904d242a2011c2c9004641f64228eae9e833d047a7c26d04e6406a7a0cff504d23fca757cf41230209a485947118896113428580268df31be4388826904ee426a388d0ad04e2423a37cc27304f23aba011c8450e224bdc405939900460b24bcf86f91e9e1e4a16fc2df118133a6225844d004e1554a1b4c0f812e2f7692a917b101d2f3e6748bcf17ba0fac6074bbd878632b2388d25524a641f438887172732082401182c9108a2ef4bcf84af01d652b498a917905c20e3a83ec90727322114407809724aa02bc42294ad101e494c406907d002a21141fa87110e2e082416487b327fa03fc8bc879505224faa9e6c7370db61e52483c7e5120d410e04b9042a7330b24422953b0ac21c6cacc87929e9f211437e8209177a025cae78f4f04c94bde16488450882494c97b82970f254bde42282c90882159c04b8f990cd619cc37e97bca4a7211416484af0881472e1c7843c8f431f9417087b30f421e928bcc68727fa0aa43608794a2272edc4078907812e45ea2c2c0971f310d860a4931f0b0a0dac483843d24660d8283ec38f0047008ca614f0f8d36339a4a8c951222a09cc849495184da09a485148098f261aec3cb46f981fe59d435d879281eb18bc3f087b11019008e8e582c90852008c07a83ab06a21ce21add07d04d241fa1acc27304da43a205bc6ef016d03d607a80232916472c214963f0fca0d6438b82c906b60a441a8822d075e4e44305844b2226009a1add63f27fa4f32011c3590e221c5c38d8383239610a407a82c906b6082468b80230df21ec49fe8f0f0d0d1be6452801f001e18bc9878fbd0baa52221adc3590e360e0c07a862f06b6133694b8a6086b7472c21482c92ece03d43d883590ffe472c317857525ee078c3b487110e2e1c6c164884524a617f4a5c860f26f647144a884cc86b30e0c8e580f50c5e0b24422880b101e)))) (q (q (ReplayFast.packedGroup 6 0x57f442684a4ab0f20e48d15573819247d2aadc06b00da2a92167c2cf0429538e30594e288ff1c4423f55598fde579aa84c6692a114c1e06993069d6f0ea475b4dfd882e37f2575c41d15d5134601884d0aaa703aca3c54278802509aaa7c5b52b91552e28e96529de3112c7784cb787fe32da88fc1ed223d34961c48d2490f31fb443c518381d2460a7fbc1ef1fed0b4635282d0883f104c20f41038ed6040a768c3291da1168e0f785a2a55f175c95749b5936a0bbaaa2c5f52d6554d610596b6917b00e445e44a18bba1282a99d63f2c0d549e29282d288ab00cc22a4129848e04a2a92c4492b0d542e2dd966c9caf1c4472b54e38c06572aa13ce412a891a3e3479426809307bc02454d580d6148c00254b9a7fa5a0c961425da41e0974af45385881a4e12372c6e5210d52960db84c725b50bee0ac82faa92f0c941d5549390d20c22a46c4190fcd48169f69204a91301ac29180e6a90704e4232547190024a127c0cf8100094e16069873d0aa2556a9bec12f2a1523c64788686a6c31c6c2ac973f098e22a422c8559025e5bea95ac4bf25694a2e09c928a9de319bc3408ef0a67f1cecbd652e7a5be379296bc44b089a333a3f3c7e72a9528ae51583bf14914b3650883bf14194b0e9fe9776a56b145ca0352af826a1192954c3ab2a4e0ec2947c4152b6e5d14686527b9b1a49a668696c4918b0f94462524d8a8a130c916c40d01a652342865205836610341da946088c311842c949678f0e259a8ffc50d004d3d467a89104a3a721a48ff445f88be164a8e8c20704120a828a6c8590e3d3fae2b48fb8892b172428b84949fb3009caa84fc58e7a376a77fcea70051384e7098336835706940d58be0948f28a41df8a469de34ff422694d5004d259e3b896aa8bdb136c05641a98f9252920d3c63128e102e62f685ef0352069c4b380b89463055c03b819e944f28c44498a269c274d8419a4ddb8a8a1f1a6ebc0d32ea537562098fc49ba71a7496b4dd18f9218dca4381512459370e0d9840d1245368e41e8e029a931ecc6c6449388ea145c2494d458afa1fcc3d48efe9a7b1f443f5840b148134be14083b09a5b047c55c4a098fa2105c504441188224a3a55ac833156a20d2208c4110b82503a46ec51d11b9139e26d84e70c1d343e00c815329051b4e35a86d29a1b1d1c013927a99a30494a9a4ccd9a5a35246968d2f1a5a148469e40c7818e4b320a2c521028931f6a0c95cf272247b262ac3e52b711e3e3c886550f1d30961c8826e980f103c41c91f12b464a9a602d5b7240a2ad63ef885494f33eec7ef86551fb1275e1e689a893ab576447c95b29353008c6bf4895814a38123e6d5d92b6602cc9c2402380462e42383c3f3087513ee0f497c486c707b46a142118f9a0d8a011c2110e0e008c55a8895292e34146038db51352232c53c8db509f6246c68792fb1fd526a61c4815918c237fc16c81e914f214ccacb811b033a0ce419a87b92c6d225610880ad00462ad446595248e0f008c55a8d05042236d44ea8df92e6230146ea89a9199a1c1c6868151290e0fbc3e48895112e0c0c18792ae8e0f008c4ea95050e0d26a638389d500462ad442289a893ab1c1c01189d503da2124b8c856918492756383802313aa2ad2465c38923a11c1e01187071bf23742383c0231a8a368c4eb838900462ad41088dd918fa34146da86230e0e232a4ebc023156a34146a28da313ae30941618c551569232e6ed8c071a1e232c66849d783da30144eb8dd29b472ad40118da31b86553c4208ab51dbe0fe47858441050255826e1cef11ba1368e0f683d91ba535166d1821100463514bbd8a789b47008c10881e9015934960998d249a8b0e1c63d4cb7870e22e2011c02317212bce42481ef24d9237631184bf2ca62372011cab52912008c1088af30159309610880ac95e7211c5794bc190824b9a579c1ef23a52ad61e18d44929f07bc63d402380462e422b6c37d29c5008e57992a9004606cc108914d01590c46765856c80474aa4a4483110046250e0f9967c86233744954948906225cc49be8dda86233744a4492a9042236d46eb89431eb2247c444853119a2047460381492ab2253c1888e12928726841fa82d9070649c49e0933510ee4dc4131822d05220a4c28980272b9d21de304860b075d1d9e2fb86091019166e330924c834306b43ee83ed034113fe2a394e523b249a2108c59b2552554c31487670422554c2cd92a929e24ebc3148edf1bb2375c6ed8c071b461f647b892bb2a66343c2d780b30f924ad432c8a790a8a13fc6e14211aaa6166c954862904221d9e3f28847134613a440742119722554c2cd92a90c523b7c6ec94b918c208422cdd2a90b3654eca49459baaa6079c6038dd70b36554c0f694932552211c8f781ef14f22bcc15c8feb1b46343c035853b25f621cc073459baaa6524c954884703ce133c2cd932110ee1d9c6eb4877a67e0f4c5e047679722554c31492a92926211c3f2880f264207b438291ef03de29e455a8cb702920ae4035853b01ce21dc43e888912864b0c3b3811d0da2309265bc3d3196d52e66ed92c91a1d4aa6ab98d4493ab374c6828c05034a2754ada49d79a1a4b246ea49d59d1e0e246e98d05180a275c4ea83f5296637549548d0d02b230d616c9271186a52e2aa7d54f1999571e0ac86ceab6b0f5c6664eef8802) (q (ReplayFast.packedGroup 6 0x12cc05685ed19e95d963b38cf501595d8e21b97630cd2121ca0f833d1006183c47385ed09655d8e34395cf042637bcbb0d62106795d76a1389f2aeb30f0c563575587b22bfaa72c4012a7e52be0599696a8db100416181e32841508e21a9038a843212c22053e993ba008a9cac6190a7a51b2811d3f7284253922a1c4c30a86508c8fb490d8bba2432233c4671f793506001905a8c130b1c31e890128ba155478980c90b6217dc30493952cc916761f3859c9a77408c8e38d3b0a4e5e446a0524fa49e4e322e4cf1328ba032439e80a100c20a920e3c5c902a21f242b98637038e4fa25ecc4ed11cd2f36a5795f522f125763638794912f055480e941f032d17c64ab8bd912b9071e0a88573035a172423a885f0be2225c27c81c68b3b23542ce9233248617942f18bcca8cb14c4a32574987862a6aba0c1e927455b4e0fa905cad3f0f645ac55bb87b22e92a21c2051c5545667ee91591bfb15fc8b84bc98ac24faa24cc06f0a6e1b4424c4639979218e401344618aea175c09b84611265227e0ef8dfc88c3175423045018806140439d889e88bf175422f44638c5a118a47bc0972b7518e63a395a48c37114430d88f689a718e45c88a9917122dd42b9861b0b96052422884d286e72d341b98b28a547103ca21490d870a0564099807f03391e5eb0b8acd00da2a42234d2a308d21e5a269c4bf08ea145c48688f309a54f8605a93e110e65a7ab0bc16700d22b32ae1c7d90fba2d6a47bc47511ed50ae4eb8b90a46b2e8c1e68d8e9af32e2c1e68d7897df2fbc1e68b14979310543f34819979220627e2c1a5016a523c91a96969b6b38342d58fc497d318746da49d5897e1cac4ea4be5ac2e0a9a587cbe9079a2c3a585cbe5079a2c2a912c5db28e924ee1bb8cf8828b1b4449d81449e532e945ac83ed16252246448948682e301bc0b84e1f9e5240e41298ff499f71c2491248199032570c67d48199032387a6a2cb3f17462a640908d44a14b54dc8524e1f9c3e2f2a9f8c3cd1531413eb698d589b6714a49f84da19b664ebc6d04f2b8192154cb954e118c6e1f24a158e109b6b18846da48b19e5622c4827572bae561442b9fca591ac614bc6b6573380063cc2b95c50f0b5617dc32c4a6794ce01a40368ae094cf299c03789f2ae3f2dd40378a98ae3b5aec55740b7809a02da9a2ca15268a2862b8cc1490b9e4fcab7bc4e92e1d4ed62998a14a3ff004402093b4a34b19a48d24a7b94de29ea8d2c6730e493876b8c852b0a32356a6c4cd89079a2e7a6d2ce1d1b4a36dc28b8dc49b273ac40dc4a43a34a1c7a226cd931485056e0ad96f68897112c22691feae3709fc96b820904fa55fa9eed3dd26294c1604b9304ae33357c28b8d72ae2316d40ce57098ad6476c0565703943e320429c8d7518e1060602b8181070e0654a90400d801a005c05346ed8dda590ab80c09729b1483602a920cadff046498656e58bf65e22b70c3cd152d5b5e0aa81da972f36041e68b96adab07dc49756cb8d8227baaddc28104fa3c2cadd4ccf8d0211346868ccead8f03e401c8ed4ad7f2c7417756b781fa24ba635c49118de31ac2938a14ad67123c10f56ab885a24bab47c52f0a6631bab3fd3dd033156ee8bd8830aa5b123c34754558c5247aa0c8c57f004505f60c8817d0b8523f647e8b0490c71a8c4315439a7da076a9c0c3a91df31e8c17a4eb9807a3be26cdcddb0b563832281c5031655114e0c784408107015c01c80fb0105087e34d803708a659fc10f4ccf8896333a24fc48f093d365e104920f22f536561fe843c928b1bc43b7869d0d76587c4a29741193214343a44a758d3600dc11c804f09165b8cad8488189121a3a256c18f03f5128ea2a92ef10d1127e018868d094654b4add40838106021c24f84ad1101297652e85331b2d29be53a8a6e96db0d4498a4b5d8d5258da52eca5d0a623ae252eca6f0a6e29725a2c6a728712b364fa8a8900d62c821eecacd07ba2d741f28b44959b2d4c5b683eb168d2a9e29a852d13f5290e6ca8d9b0a5a36b248acf1301921cf448a85f70b564e02508ca4300de28424f4c9e9159a01b45535683955a01ac63748fd93ea2a2459288fd16412c365868b0b08a22c3ab3acb9f0e562e22238c4710c1d4a6e94d83830cc12dfeb3a8b7f0e1a2e82b3ac7090e162e0a271cc3b09c61c9ab37c66d0cf61c7ab36c6ff0fe159ae0019074accf47b4408917b0df14f6609d96d127b1598e26280a11f3221dab2fc23f2119594e7038215008e065ab22d59f23a7474c10a563987fa5d8ab18c8010999589e0f18f70aaeb19b4aba51e5841e0ac47fa49378bae21a449b88e495d31f4c8f245498a92130cb18919295cb2ba457d870d15c92ba6384870b15d1258629684bf12c1362e08a95909adf362c384870b1add362e6c5870d1ad550a61f794288887110ca624a51ac4e284c0378a50ac4f01ac0348c56ac2b212497c47db8fb21f6c6ac45078a0e170ab06c1e70881582602284f292471edcb1c41af82b606bc49140c3898615240619382ac0f5bc430756039a921d0c31891db23da568caac95ceabdf0c94b0195ceabd303f407c8198872f06cc1cb55e78bf62f8a087c035021d0c5e056862d062d23c636c86e08fd31fa42fc97ab0bae04dc47855cb8fbe5792807d00f04723fe28d1c8430aa2468aae4d467233556d60f085db0c52) (ReplayFast.packedGroup 6 0x19402980e512de578428a853d00761284a898c95288600a2342c06703be055498b8023239e24744478e09034618640cb811b0375110e0338d05002a224c2b6868502aa19042218695032a3a9c20081df02aa54dc0ec88ad00a600e401446958802110c0338d05002a224c2b6868503be0554320953703b222b4029869500fe177477f46958886019c0ef815503b2341444989250ada4b3414280530dce021c01e8e2a89434edcac584a08887019c68288930ada4b3434a81df02aa110c4b98435084e38240ec92b314665db4142965492e7019c449856d03be05540cf81970bae3ab444b44438802019c68288930ada28ac0ef81551c1254dc0ec85fb0166034c06780271c5e25ac5f1802308860efc513492580ce077caaa4893924a15b403381df02aa0e2498b8023002a0e2468281df02aa1004a8d80cf2a6e224c4b7c19b0bba021c008803d1ccd249603381df02aa0e2498b80230ada065c09688938266546c06980b328be25e44bb889312e91d363a691608d2b019c682896f0ada24941eb869492df019c321884b0712077c96046df841619c4102868323991a164b783bf12e515b699280668887293c5248893148900561e9806707fa0e1cba280150d0a026a00ac06703be05541fe81d924b654dc1c39745002a2f8ca2f401580ce110c1fe838703be54dcba2856d0286005404d456d83be05541fe81d91a0a0e1ca9b94c500b657cc933860d115a066c0cb85dd279e0bcc8fc866d05d21b7c01e8285289a30aa221c06702aa077c1c383fd03b254dcba2945f03be05541fe81d91f0604cc1c38e872f1504761fe81d92a6e212cb6d844280cf019c2b68ac306e2313c687811d0c860f346724ac38c8615b456183cd03f6313c1df8f711a4d313e2b68c4e944b0f6466f4925944a28ba2b6c3d30ada2b0c6948ac90ada34a41628067158628b442289250c5e3c7c655cc0f1d5d24964228d0f00ce008c08f89dd124a1e9c40583c30e3632aa694cd291a1e019c61594e519b515b61ec8d371a1e04747ac8ac3150a247c444856d193534de1ec806719bd32163218c849a532b0c0338a2c9a3f32bc9278ca4857f01a415f8e14944b0f1c5124d0f80ce0f4c55c4ce5877e53a4a9581471b86339264bc10509612b0e56183d3189f019c1e68cb2958739040f1806708020b0c1c7843a95070f3468f83c71ac906be1e68ac3078e2b5a033cc4f0366325c03386430d0a10346e18dd5035e58fc2d7814702be34a45418bf11a6e343c4eb4d379eb2247c44492eb1276295a694c067079a2b52687c7bb0c5e4a2a16ec3cd07b20b7264bc3cd00ce190c5418c4f1bf610346e181af0b6a17040af839115aa325c3f281b3081a0ec413083af05c2398ca429539106a49a401395a31a1e2fc437d82130c5e4a5419e4c978c860f344298dcb13ae047c67c935118c5314e3dd92ed1f79313e1e680670786349a541c067149b0f6491a42dd878634a2108c2dd0421019e0339427149a2a0c564c8451f1202b2541ca4d15920e0c033942707b2186457f8d1b19362a148e385150a4e4c1c6e64a4d95920e0c033942707b22934422975914423c644054a4d8c322a0c1e18a4d18a634ec6774ac980ce1004a1383d9266252bca698aff1eb2247c4448d1b193654745424a83ae922b220b9d1c92b5205ca4d3d239147d05ce29980e680cf019c202801b02e626961ec8de48bdb0d9c58e417380ce05cc2f694eb124e21f429e840500365d722f6c40500365d520b9c067284e101400d897c80cf17b47ac891f111205cc03389a70bda26940b980671bf62a0c1e18c4e95073d64493887d00d20ac41e180e70a7214cc2938d311a6e537469f49a582e6019c4d285ec934f3464a8e8c94934b3d6448f8889134a3464a8e89a6934b534c4d249a787b2325a4d2c3c307b2354a0b9c067284e2a0a033c1730bda019c30c89a529a63274a678d1c934b0f0c6ac40b98c3202e2033c1730a7a035c2f68f59124e21f448e888f2046288420081bd05725a5c1e180e700d2019c62887e503661fbc0268619079a5aec4d289a70b1a26a405c975e82e717b40b990238c8651b2480c90120454f8606b96169b2714749f04a9f812a364a4b6c4c72cc513fe54f896c861713fc7c3410f8616043a6d2c44b2ab9186e28b861a816f036c05b493b86fe24ea226c44d1b49127e12c849ea67f0b1c99f530ba6160032a52c72b2a4d119e3db8466961f008c5875045a5be4112778c5bb2a9d2d162778b448d0b1a1477853efa7de04ea9f4d1d129714b0e8e892c2a6c30084a524f09803e3c222bbc5772a89343e318953492db4abc9b044ff953e13fa340c57b1a1d0d6e28a896c85d31a04174435986b20d6a10dc2f704350dce1e6837282e71004bb18dfb03661f94a1387ef02e528863d387bb27d105ce51d8a2102963d6448f88890b9e4d441bb811f02e6008c53387bb0b195d8ea1383c3149551b6a36853d0bda3d64493887d2ebb0ae41ec80e700d2326aa72c53d1eb2249c43e82bf00d2039aa48d491295f0f0c6ab5491878e5a7aa2fc0d3004e517aa36d46d12fb0f6454247ef8fde52422f6caf92eba5d54a75892710fa14f4a57891d2406035c15c975901ce53940d984010fca0ebc17083b104c60984a0785bf0b6a16bc032963f23be19044be8aaf14ce4fb4bb18dcb00465d943d38581089e))) (q (ReplayFast.packedGroup 6 0x126c01180b902da03842e381c12e6212ae6708e251949126e1e980e128d2008c0b68d2d0172008c2e391fc838305b451240b982da0f4c0338bc4806300c405c416f871207ca0b6c16d01c252cc011849b01c205b40b784ab0712171c0e083f3278249c413d843d108a25f224dc16f093512ae2b6849b2966171c0e0c4ab150d05be0b680e1004618cc8e7891b248648cc0d2817b059219141c481e909fe10ec1ed816f03824f2c68d4645804618cc8e7891d111e06940bd83d92ebe2bfa319c06702f60f6460a44998cde333a0b6c0e1093205b4543973112f915b6321806709f307cc63040e598c203940f9449981c205b432186190046171c40a849b239e2474901849901ca12ae7128a3a894304cc9a4819681cb0e2407282d907e637fc9e0926f275a49c40ac8e951c260a44149885d04f64b5c21e884b2b8e098c25595cf23d912662e38e2500ce190c0f98c61147505b607088cb02d905be1ed83f924d634720b6c0e10ada191401184a102da34640a88c9502de2be20b6c6450942008c0b6815109325cc464e816f1601126625080230c8a05b40a883d915fe326c0b7c37729bd05b68e78921127a247c4449397123648cc0d285c70ae618643198d1d158230f4b98811f029227749fc8d1b02de1fd40b684990fee02cc488825504b633f43b084bd09f2153c683464589fe0fcc1c193c124e209ec21e864324ee212c9b88a211601128646586450942008a322c0670c8613fc1f9927107065d149e09277076a08b413189971096573c9b8456d81c21914465856d0046473c48e888f0b8e38940d2975f1581191607088cb01c2008c2b684a08aef019c60a456d902a190c1f9838327825d14938829309fe09ec21e884b26e208b4131829125ae573a27fc1e918c112860338bd31772267455043b5858652aa072c20b040a384a070c4ff00460f0c25081a50ada0ed41e180e101c915b61e180e109fe4c6c07240e1878613fc01184a1034a038498d83b580360f6c9358cec81c30f0c2b684a11496008c0d28389076a0f640708cee8adb0f0c27f802309b20694a48931b00360f6c9b7926b157d13fe01183c309b213fc6ac85c71c4a473c48f88890b8e292c6578ced024a0fec18f816f2f022b1a27fc4d90786008c8e7891d111e06942e38d5914963894676838307f644fcbaf8ac689b30f0c250c06717c1126e0338a0a876b07a41c48c7a83af493c5e940e1ae9a49aa067c53d2881019e033869509fd019e27f977b0942019c6eb84cf03ae13fc8e78645094218c45ef87e5124e21f406b80cf0366019c0aa80150c820f3424d9753081a02cc06583b501c60384158806509b2156438d857719ea131460f85590bba3a3cb2b84b929ae573a26cc3cd10d9126e00a83cd0a4e35da067c4a100ce375c27f80d70942019c32086450fca033c2eb8316819f13fc00a80d7079a126c30c864b124e21f448d88fb0942019cba980b30ada038c06784d90d0a4ad46b64685802a1864325892710fa019cba980b301c60ac444944d9879a356c6b3845104ee1362067c4ff079a005425080d70936191430c864b124e21f403397530166038c158891b11f6033c20686850fca009c38d876511264af425e8cf504ee09cc2bd9533008639e2449c3cd18ad1d961e680151aed1a5603385d7094219143f280d70c820c5a342c4ff002a035c1e6849b0c32192c493887d0942019cba980b310da038a322c015149915b61e68d7103ae4f8c6ae449d9c6a127227fc01500ce0f34250977d14b112861e18015079a349a24ec5dd09fe15649448aed062d126e529969a8887082c9b943818c8a14dc3688764802b0e0403380152df234141ec8d568703019c00a96e9002a019c2b681df2f6e06c444b403d8c3214e49728912802b00f4033856d0702005422188451a0a077c5258caf18a25e142fd860d058a39f48f2444380ce341400a838103be05546ab89c7195e27246688023053e579cbc2401580ce0e042b6803d002a341430c8443077e126c67044438702110a24dca2d1a3e26bc65285c70b9a51bc0118cbb0a6613fc6604443878e0efc66f4381807a019c0ef83891ddd03960728d56853f100485240e587ae32ba029c91b24864e346f5403d8802019c01e81df02aa110c06b88ad02e900f62008067007a077c0aa86411c1207643038053086a0a1434a90192caa3cd412380e520e5014e0338d05007a0e2400a81df2a6e0bb40aa88ad03b2110c02980d3019e009c7178029053e010c640838901ae190c24d856f00820e0224dd047202241647ff834b0602329214fc06703be055470481d901a638bc0139537115a033c0148443007a014c00a86410c86010c30686070bf6578c326884b0dce4edcac5849b0bba1274a6b93ab248e2042072c6e70bba39da029c0671c12181c2fd81df02aa0764a9b838901ae00543208643040e0a7c02d945f01a65814a908be30bba06340118d9d0ade3f04833906b206e0014092875504b230a201ec401002a019c0ef81550c823824a9b81d9115a181c072868500a6128421d82850d2a38ac01e96008d2b0ab405984430c32034c640974a89431284373468580ce077c0aa81d90166110c30c920708760ab40698d9d2e95039603381df02aa07640598e090c0e22b4a9b844301ae00546828641262e10ec01182ad239e249c43e82850d0a) (q (ReplayFast.packedGroup 6 0x335a4fec1e707fa10ea4eac90325020e924e4cf151df615fc71949c7965e0fbc58349c3867a045419b49c195ba4c7429e8b72937f0ddc51d497592ea378a4bec97d141126be73882a8933b08dc7a449979ec210e47bc49938a7a4c724bed4172ba125e686e9191049e3e324bbc617174125d61e38d4e92e72e645d18b59162657545d24503a922140a4b7d44f08892526594800b0cc924963f58e05076123fe2d585bf033d238e60680b9162923064248eea915b30549c58dea89272ec45d786e909262eca2d2cd011b8236f46cc8db102961f2436885a4912f052c0b846999746449434c489382be581215fca99057e2e7a441c3ed07d62c22436c3fd2c1917862e7951d25562b621ebc7290bc10efe1eb8d4d077e335a1ebc3d72abd219642381ef08811fd69db88e289a72d345c08ba50f92134a125ce1f04963c9412c90008fd319bc59347658c324ba211ac2350eca5bd4b2f47cd993a2ca45dc81a918791ef67c88f7f0afe3c8a11ac7651e9208d47aa47659ede5bd48594761a59230b234ccba50d2b2c4c5a6815107de53b4965468595320eb45a6466f965a2a2458283ad163519966498bb518722c9c9648c908cc7323c0338b28807700ec9ec464980465bbc05c8ba3167e220c54c4645991e2ee46158b292a622aba319cc8f01722ca22f0ca03162607145c4424b9c3e09341258f2e8b07149429e89fc8aef1fac7b884370cc5126e034849a8ae315c421b843322d915c6a1190728adb5af457f44998c32192c24c8af88a275594460930e89b33c0c7e344c18c863b8452e8571235212ae6158cdb0da232ea22ed63f0fd6117416f95328937173c0a488652a9112662988ae688c3173c0a496c32a91117e3da8d8c88bb009c064849887e30c9c47f421185b25a441308263045a33a499d41d787060fcc21f9277109505be1c183f305b20d7c938864324ee212ca4a412387fe19842cf8e3f0fa218fc0ac85a10245033e9d181e907120ffc71f8159042204dc75f85d70c7e15d442e87e90b3e0bec3e8921d2f56033c3a387bd08be118404341258a2616f441a41238e8e24ca072c383067103862ea88a908b24a242ad87bd06564cd41af89490961033e5748d2a8173002c01888450172035c01185c700ce190c0728c9901c2033cb3e94ad03e60e1c8fe81250955033e01185c70c321924070849b00163264072891b0062019c09195050956033c9ed4123958e2f4458040e181ca008c05c800b00622114070953b0245038607280e08247019c5e2909117f5039601185c70c3202e4324891b246600c400580d700ce190c64c94c901ca033c82784d881cb2114a56816f2cf9033e324891b019e2f4497d8cec819f075c5f04031819e00c41e98cda80630f4c01180b90016033c64c80310b8e1864324891b11f648cc6709449198e039466086190c92248449e891d11ea035c32182b90f9a4e52072c0cf0172008c2e386190c92246c91988fb0062002c64c8ce12892331c15c9395016647dc65d803d185500c6067802300ce2f140708c11024a00c2070c0672a3e2f12067c00b02465cc405c80d70046171c03386190c86192448e920301ca0fc40678d19297e379a067c0b90046171c30c8649123a0fc424d864300ce035c091800b2e62480c07287e523fa046c4d08649124e21f429e82b901ce019406780b50166035c070838928b202b43248921127a18c426094bf13c611746e744c18c6226f4683845d8986144c39487450e821d8cae7932a87e3019c60883f1024600c605c80230c32171c324891d2406160c493887d111e002cb9880671326305c29e84470c3200c21f8c0671822019c01185c701721864324812300165cc448e83f1124224f447a8c1717f6035c32180cf2bb256cc4ea80b30e5212f47658c0087e3048c0338c110046047c0338aa10712008c033811f1542046c05c80230b8e1864324892710fa14f415c80e700ca033c059800b0fca0fd416f8921127a5cc40338c1707e22fd401e8bb887e3265464191f72a66300422e872b294254f2091c0230b8e13648fe83c31aa2002c64c83c31ab20f0c26c80230b8e1864324891b25f633b4091838901720f0c08d80230b8e1864324892710fa056429e82b901ce01949048d33007a3142018c2b9019e039c0dd804d006107061fd95668247008c2e386190c925d6424d84d880ff0064332400b87a62894a48814f296607040d29491029e0fe4b1f87eb07b215b474783890172008c2e386190c92246c919800b02a24fcca4780b3093247f408d8123190654cc03f92090b8251dc3a38dcc8247008c2e381c1001605449f980b32922053c1fc80b901ae190c0918747191651dc2b896a8824702e40e080230b8e1864324891b246606940058151291e0f646e6400b8172008c0e081a50b8e1864324891d111e048c48d94910ada053c9a087eb07f220541ec8e8f07120e5406b83cd138226fc4e18699001634243a394770b820fc467f967b1a06538408d9209190601fca9943f1807a30fa0a7c56d292205341ec80230b8e37ac0338619182a52fc68d414d93420fd4747838902b24ddc61a400ba4665b342f0948f09820fc40a7814d0015125e03684968adb070401191cf2eaa126e48e888f034a5d7a0e0c3d90aed02e61e980b882db18c4a0d40b982da28b41e980b881c32b04a5f8b008173) (ReplayFast.packedGroup 6 0x58fc1a8822d1ee60eaa025c0670c8601ec0f980b90aea0fcc09a87e50c5e012c1b5900b02e610d47308bb7201209b481680ad062e498c13d85ad0b5e0e9c1b44173817218bc80580670c8607cc0b985d500ce190c0f981c10c8905ce3f2964505aa0c5a025c13500f6019c32181f307e610ec05c948b0c5e05cc2d685af279e3bcc5748e9105ca0a1414392d7036e21a402541b7ae1224ba0b9c0670c8607cc1f9843f017218bc3f296450a2620042118316826b019c321807b03e602e41f980cf1096110415683d300ce28bc55d8cdd178e30b401e853d00d205ccacb8cbd2b02330a054c5d7132501ee0db8221017218bc3f283f3070e0564bc3974526fa175c1c08439176e203457483d3015206742c79221089254cc8ed807b206102a605485d7026a060c2c584c12f5e476a1c0c62f208a0e1c2eb8159087a0e040ce8135023a2004472844915d25c221c0c62f208a175c0c192210b22200408e4221817206dc31790450fca056405c8be30bae0e1ca3a83f326324df419f8ae911e2046c0b38067083a2b6c1e982212e4254cc4b8898d2b2e14f44d6422191d212ac7159013044240020dbc0cf01cb0f4c66f40cf836e390406787f300160e0407287f3019e49dc2bb864881cb033c3f9800b0d7a2afc35e81b7019e008c2e387f30016185c32183f30f520e0c16c8dff27924cd48e7891d2406384c91c889f0f4e08640728b130c662a64351811b160a5c7c230489f8706033c01185c70c2e473c48e920305b2384c3f989190236274433684868f531fcc324c6430c911af6bdd81b68b2f1dac53e82a6836f033c0db87f300160e020dbc6430fe606dc2cb80cf29a619222cbc3fd070e077c21d843f058a227c42541b7819e1fcc0058643036e15dc0f98c61070115de0db80cf0fe6002c2bb9277070115de0db80cf0fe6002c321814d12e50f5e3d48b3e836f033c3f9800b13c105be1f987c32ba219840ac88b91c7e0b9414986c7076206dca6c86f9248e56440ba90ef074a482425540e195ee269c9e740cf819e290ca698576819f290c07080cf0592342c1ec816f2e822afa067c0cf01c2290c1ec816f07061fcc32181f31dda25ca067c0e114860f640b787f30c86033c4b9416f87e658fc938838327824e94108864309f1048e1d5956105ca256208ec4a70df1012eacf804a81c303840b794d30706005408e94331c8202b4b4483d6823b03840b794d3070605841fe80150fe6190c425811d2b32078c05681230c5a05845749745290623c41eb968908b2165c1af8027050a08ac49a416f81c205bc2bbc015070105be070816f07e315dc4be416f81c23dc499b9627002a1fcc321884b02de10cc09196451d5e02740569479283e11920b7c7f301c20054321884b02460ff499b8d9504fe5584aab88cc81c31fcc521816f29220384091c5d507ad03863f9812314860e0c56c80e105861fcc39183ff0246290c0b794910706190c9ea8b0124720f5c57b85f90d7a2c1499a832907e12c1664b84b696031be404b826522f61cfcadb40e18fe6048c521838315b20ffc0708a430fe605bca4883d695ef48e472543d796522e7c15983d695b3190c4258ac387f64b1a521c3d913c30f5459f49599da2012a1e0c3c1078a2cc224cc6f11485075e7ac84988097012c4f041c18dce022c12541238246190c0f981c10fe6190c0eb85a18fe652441c0c3c516b107060e081230c8607cc1ec83ff0cc2167c2cd863f0b4210d4ac487290c2e0c5c2ea8b290702479450149298c5a588a2d0c3ff0cc2167c394863f0c2e0c5418b85d507020c6c2c38c78862b21a4922959f0b2a18b405641c182461fcc18a8643109607cc0e0431587b2280c4948b2905620f5a091c5d7070e15d43f9864307b20c540f485a12746048c4258445055a0f5e30b8b2916ea2e7c3848d10862b0f642eb81590aea0c544ac83ff019e1f4433093b307ae167a4acc3d90fe6190c4ac831507b224a656183d512512b0e3d389c1a51202b2494c92916790c562eb81590aea0c5431f83ff019e1f4471f866127a224ca18ac3d90fe6190c18a8959a74a25ca18ac3d90fe6190c425838712b21e9c18a89730fe62ca450189c1124224f42eb91d30dce05641c383f32f0e4df45618ea912f20f542554ac38bae474c94683a509562b0a4acc6171406270448e895907aa2b6218ac6e720ae594c8399009062a12aa576d3a50bae15d431f866102460c5a56ec8e906c9264e09a95d29253185c56c8929132627da1c0cb3d16322cd4159838095b32cf45a1870927e92b1e1be904895872cf459b946516312b06a488ba28be3185c3ec85f10ff10efe1df8b3a957f2a647948b13256e2d6255cc801066d2a866708bc5194a0eb455c49ef8c5e1f9440684310a25220e98d8ba490c7220c5a883e9162d1af643189ef0d7a20d2543c62d11c9242629686d1121129f60648fd894bb487c2fb8e48941b2a8c506806b1841294e7f0830d061e0be47e64a07940602e453e49e59e9a18ca1b0ca0713ea0d844f24a4f9c46174cbc74a3b947602e44fb430b97120c2c5c04a4ba59e2c72524caf71542005454c4a479406019c53e4a458bc650a251dca4713fd16665ac8b9f0b322e92519c6d11b5528ae0b380692875289e8838f55049e4232510cce3194e0eb45e3456d8ada3052456cd57115a346a505cb410016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x495404b885326fa101c9f4955129fd086e15f80a90aea175c0ac93c30fa6170c240821b208a18bc18287e50ff6303c37c4305857e02a42ba85d702b21f4c2e18481208a19e433b86730c5e4714014937d04ca1be215fc0a90aea175c0ac93c30fa6170c240821b0cf219dc31787ff168a4714996858e84374114334862f0b22239409793b109de19e433b938302390846108915d22ce1d3c8b4421184221d643a9916e84231d348af41d78ea21d5c3ae91b483571d543af91aa81cb394442181f6815318bc0ac80a9070e4b7c0724173879a0f2459f40e581ca0f34091c3d31965039659f83c916d1038637c8ea5181d033e0bd8f1881375a345c5404b877a2d62005c00b002a0e0c0678b59077a2cfa013d6f124c50056070816107fa005402586432986390404d81d90cc6280c0598027057d026e02580e1002a077c72094c30c86198c54c8b9f14060acc2e7853d2d3a01a4493887d01cd009e1fe97452a36034c013809a81c3002c070804b01ca05ecbdc812326362d6454c8b9f1e522c4c3ee949b118618544b48b811c02207449f8b888247012c070888281cb0394070804b2636002c5018f29174a2c4c4c3859929362f5c422861506150396070800b16b103860918ac307f6012c091817b01ca02e4317800b02e610e40d580cf0f7603844e181b7038318bc2ba86f90bfa028c40087fd09c2581c53041ab8c5e075c48e888f0356402c93281b72c621be20dbc0a1012e49540dc917b05b6482a0d5cec9023618640d581ba82e731ec091c0e50c8607cc09192d082df40b4b30826d0e2e121c804412387f6048a09ac67d04d240a2091c00b009602e40728845024618bc07087bb067a046c32181f3087650641e1864303e604d45528bab0b9e47f209ac1350b5a16bc7798e9115d20a1c142892f25ae5c2209ad7b5026a38ac13d822d036d04d64e086e68247190c0f9821b2b39039602580b925be002c067c3d32b3901ee8ab8fdb0afe45aa025c00b292204d2005c0cf0c860fcc03d97310fa23ba477a92772ba21fac0058387086e10d464d9589062a012cb37956b0046282c09f8210809710d421b83150e46584c75d862d049600ec24c400b80f65cc4067800b00960b0c067807b2e6249dc77a8aed193657441f980e52472381c95f812302430a4c7a640e5ae6203940b7407b87e605ccb1f804b00f604841c184ff1bfe49c49e093ad28322bdc149829126e24b5c7bd4121ab1201ee0b9807b07060b6419a833702361e9c3dd8919004501ee0e08121009605cc1f983052e8e10cc07f80f701d6112c03d831f81722cfa03dc3f30fca18bca458bb7101a1a9403d823518550c160e08121070e012c0b983f30c865d1c21980ff01ee03ac22583d3060a04fc3198fe506a208d2182c3f30fca18bca458bb7101a1a9403d823516510706090804b02e605ec0e08023070e04fc05c8435086e190c18a88010c662cfc108c2d52a1e0d4c1aa8351041e0c7c71b9737244d07060908387009605cc0bd83f303822cfc1f98387086a08443f2804b02f610d421b8315100253cc1a883050dce2ca418fc20f1fea40041208ff0862b10d421b830f861e09cc13c903a861f3fd413b9002838318bc3f283d303810c1637b858c838310d421b82d50382175484d955727b222a20e0c6e7095615c413990008243012c1da81c1060a02e4011813f167e0e943d3891902422a62182c1730382012c63d82c3291618bc2ba83f32c7e1f94108826104c60c14b3389ef0b524f3c1d3926309990c1631787b701fe03ac225868715d216bcaab91e0842318bc1d586f905ca200492f8a6083830fcc89f804a82e7012c16180cf02e60e0c0e0417382e6033c1f98305275a0844070800a84230fcc16c93c124e25d140258335066e046c3d389190422008a0b9c17307060c1606781c181ca2e8a0b9c3f3190905be5a08a9b16562b1c5d0400b80162e8a025c04b07e2190c0b781f3019e5cc493b8c9b03820dac09a861902e50706b9887eb2ba249dc3e88ee90e0e39ec3a1828103820c54acf92451436282a0e0c92f1d7638aa0b7c04b1c7e0e1cae892771dea5cc4576828702dd012e1f9864300960e0ca69927127820a4414992d7038213e41f987e505be50641c182d91d2a58fc93793c124e237fc96f8159004621742e38613239e24749018e132d22098c5f882130d0d070602594d30c8613e402593a50299012e0e08ac90c860c1418781f3266e02cc0258643148e0afc594430f8096070459f830f063e3c7cacf9245086a286a18fc30f00960c1459f831f086a0c5c26c431f80960c1459f8c79062f2294a0f430f80962cfcac4830f23ca2ca2187ca01216e27d2182d589060a0704025831708722cfc0ac838707e62ba44dd8b29041e430c86e830f04b65c8a18bc30507e60e1c0ac97870382012c1c08b3f0046190c5cf8633063e4122182c159070e0fcc0e08ae92ca6012c59f83f3087e58fc3f28c79060a0c6c08d87a71002200c48c892f00460e9c3db92b125b108864cb843708663dba0e0c04b026b033c5d1404b80ce190c09a81f3009659f40338643026a07cc02583f3019e0b1430c806708760dac64d817387a628bc55d849b178d04d60258ac900960b1405c85d7026a17cc2fc8316826b012c1f983870172175cb228159180602a408e96232f0e2ba4a3c92c280f7) (ReplayFast.packedGroup 6 0x54c3388679040e1b92177c1e905de1fec44f8785051e421a44fc1e905fb0a5408542ef8ef21dfc843829b0215054e31c808100ee05ec0f480fb113e007c2bd815312a60bbc3fd8f990dfa5aba177ce71168a1dac3bc84af21de421c98189511012094412b80610466548485390af1f461444334867512aa0fd40c5848909ee192417782fd1969227e31c8077261a4e0c04b86f90ef24694441c233210d20762df85af27711fce1d280410fe5204e1ea83c916d51fce17b83a51206045409d87f307491feeb5586f88fe705dc18d43799ac2357c6b985211b010dbe8ef933722790db61b68b1f06de2d1a1b6c37906da2c6a2dcc5b30b72498a3eec75f20011ea67608ed31c590c7e18f8cd488e344ec7eb857f22590f7e1ef84708eab289cac9824313391d46804826d20591d367398e750c1d1c5e3a687170ea214742938db68ea329ec3a6ca730e9a14942948a6c8e9b29cc535853d1b591c5e6e28a6f0a6636ba388c00320d10be617c870793960f344c3467f8412081c38842f985f21c1c1ea83d31315008633f8209040a004c01086710df21c7c39285a3014d0be63a68707041208141058717085e109ca12830d05f242ea38bc209040a1be47578205041610ac38b474d8412082c1d587070e9a0f4c4c2474d877a1c1a38bc80112051c4671780c905411c1e4d089ab0786260237dc5f92a851a0e274810a8c5f020470384ab0dce43ba0dbc1b70df61bdc0f482c302f61a0c18f862f0bae588c39084af09de51c422046fb836e1a0c161831f2a9a15d431785d71d5e17f43fe88012aae59942778a86836f0b0c341831f036e175c7df86f8836f326499282c30d06002c18f862f0bae3efc0978bb7195504be31c82db0bae18bc2ba8209012e555cb3380af0f621fec3db947b2a161bec88881b704c61a1c097930d2aa2596c014412f8bae15d409781b517b2163a0dbc0970bae09940db867304ce1a0237dc63904121524b46874104c91af6255898e8d071a0c66a46978332065c0a9842b12611a0e6fc867d996619de1e68b3e838f1f740e34649963a0864b9a868a8c8b2d345ac938d174915de733868b0cda1ee42bb46399312560c322863913b51916322862f13125f0c00580670c321a5c4de899513c631b40d485150e521c42322c63913120f344ed80b9139918e661997b08bff105c2cfc6f90b3310e4497459187ee37d22c6c2792165108e211912304e245ca2bbc2f5067115c60758093283e536419d451389d25e8227fc4c510b213ca27cc40724e1137e1158c40835b101c57492d883431f743e48151035a243c0d044d98e8a376a266c43f076a07ca260c1ed18c1126e0f78bc089332104a8b447b807212e2230c1e71181112e0fd81d88893098490241ab855a06ac0eb442384d209dc89c42e9972e1c2c1744417882e438c138909e882f09b413c913887730fd4a99405daf5605643ef83b9082a0172174cd69079a2df2072c3cd16f501763ef859f0fa218fc02e847b1bde5eac05489231a1a3a74174405dab96039496f85750bae283c3e8863f02b21a04241893300ba108c99b841714120764450818523f21642211c5750bae283c07284830fa218fc00b81590d02108cbd5862f0fbe248cadb88e5089206e490584df0df511263ef862f29165944b11881088471f7c2eb92310c710fc669383cd16b10ee634186712ca10d4e631830b879a2ca210dc99f079a25fa072c0a904360394185835326fa19e433b822d080e0ee435d86db05960304aa8962500510ee623c8407045a15d42eb8159278618042ff87d31a5e1b321a9c30b02b20e1c1f98ae88617086c0ac92df06160e1c1a9812f07f657ca1a9c38702b24c642168ae886170d4c18580e508f219d433b86730cf25a8c10d87d30cd20fc41dc877727790fc63e9876f27790ee69fe878c86a719d410d80e508f20c2c33b86730cf25a8c3e9877527790c2e18580e5043619e451e947b05950c2e2ba85d702b203949e195bf0bfe18bc40740e581ca4b7c185867506a60d9675882f286a719e433a866904360d4c18582cb27fa08b43e98677015218bc3f2937d080e54cc24086cd0f0e587c40740e582b21f4c7b383530616086c165841304fa0d943c1878101ca05ba1b2c21b06160d4c13e841305964b7c3178937015a293cb6a4355a21608e47c543538616086c3e98675015205642eb92df070e0d5421683532efe2b744094355870e05645744353885a4704409430b84360b0c96f85d704360c2c07e80f926bd0c2e96f862f126e05643e986750bae15d4185835306aa203c2ff87e510ba0d921aac3530c5e0c2c09792df126e056433c86770fa619d40548355045a55441b287e5080e028ca99930d2cb50d963738159287e0d94bb7838109560ee488690dd04723e321c0c3d3077a0f245a94355947a0d4e163821a8617086c16386770cea19a40ac830b0ffa28f4b2892c510a50c2e10d830b03d60404393430b8cee19d433481590c5e0c2c3fd965110a50c2ea048810860b56148ba91bb0ebe46c210dc7d30cea19cc05481590bae4b7c2ba9045043608b41b38365060a4f0c2e1848106160e7474f430b8cf219dc2eb862f0aea1be45a288e50b1e1ffc09792d2860b1f4c0ac822d06ca0d9c15fc2db0bfa0e7492a421b8cea19dc33c9045070e086c16d863f0c7619a405485fd1db2)) (q (ReplayFast.packedGroup 6 0x840248ab1193e0dac1e98c2b070630fc8f19427177500861ec81ef009200840f4825710921c8c57d8ae52931095e02481ef08820f0ca6541e980420f640e3836b091a008c0f7811f03d21104a8c83db296e10045fe83fb17ee225c5ea41e9891a008c08f802103d20f640e3836b009221241e9872304ae0a6c1758cc30706340c8f1942717f90bae38592951fb90a6e4248de484af0acca138887182502ee5198de480430f640e3848d004602ec08f80208177012457f402183de545c215848d0b4600841b5802304ae18e49d786e7014a02ec4438c130dd20acc7ed425783de12342d193af0dce012488189b9188e092a0f4c48d004601241ec8b03038e0dac44394271831071e0e383d9129e07bc222884704ae10ea0e3c1ef087611144248847091a008c024829b03d2071c5d141e9a47e5cec175861103d10bae69c8df11f321be20e3c049091a008c0f78445108e212421d829b174a0bac4dc8b29173e0acc38482ef008e1a2c33486a90d46071c63d823285df1234024804115e90bae19c82cd15322ca41e28b5907ee0fcc34a837716990a6e09f8b29167e2a641be8d4484af10041fa88ac84a30f4c51241b787a62c9a024c1b7009209446fc8632836f094496f81b707a6095a128c25104af01245944251809208f61ec8c9a841f31bc63b852d191907a619e826f247e161437c4049858601220c6c6712c21053e13c814f1eee08dc7a9414f849e08e4882412f8b4e16d40cf4127824e436c1369132824f09e41389098806301f4018810d9bba1b446d340778c722492029c97900a609441298f7880a74d94861404980a601dc093810d029e0e2403b92bf012e014c92482651a0a07a42c28441276e0e1c0248c99036e04bc3fa966723fe25ea024c1e900a6053c086807707124afc3738049010206342ee93b7070e0fe4220820f27ba1a5a107c63900ee014c0f4814f021a0e2495f86e7009202040c68e650d3e1a843f583f90bba4edc17c83870db2008c729820f1c0a542cb3f83ae841f47fc052804119b60accab78e8b1bfa3f720c6c84b08820a3c11a4077829e0e24ac4814f0712014c03b818d010206040cac19504e609e48b34195a1b609dc855418d83d2092a0c0c4ab07a601f65cf86d116e901de31c810d029e0e2417c838700a607a492a8097031a01dc03e930d1c0a15ec37283a905d60604aef8f08830302045a2819503120e1c1c48053030257d42f986692c26163c3e281b7041e39fc18e8e28831b1934148810b09d228f4a02410d829e0e1c1c480532b1217f437c8127021a01840c0823d04ae502c3918a3d036e3bc4119820f1932006473487d505e2170c850818d06063f2a12bc14f0712562402986f9024e17f4086818121de0e1c0f492c509de13a408593fb101212d4b14829b095619d4b098441077a1ff49548ccc830318e41c482f9070e014c03b81812bea15ec9c18a3c847b43bc12c824d02a709a479c410d829e0e24ac480530df2049c877835904820432093d24724961b9c23c84ef09d228e2086c14f071256241ac92150df20e1c029816721de193411d8081031218bc738908f07a62d147e591191f46429c18180350d4a01440488447214244f43cf810d0f8a15f4093414f83d210ec0a796531a4a1a2c33586a90d46054c2c2823d038e095c14ec2712235095e1389115048a43a20e3d147038e459a11ec257047a090413b918e84af09dc88582572209071e12290fc82a7053c0f496531a4a1a2c21d8669053648e4356830700a60fd41fd8403046657d4518810b0bb614549aa8023006252a448d92430c89053e0f4843b00a6053c37c80971f3219ac339809704120a3c84386e32a464c44a928197103a0b5a0a7c053029e1c8c96281e912de10ea0a7c1e90876111440083f507f6053c4ea81b6829f07a421d83fb07ea111440080531a4a270c2218b1d14fa19d4a0593b7210e57d434140e9996e212a029d7bb059207a40748c491a4a0e2498481530d161a8c33486a900a60a741198bc90f21014e31c82c901d207a46248389261220fc0a98d250d161a8c33482ef1e9a020403b85c9284e05ec33687d50d5a48e4183820507b613ec011861d2706053c02985c71731053e0a78625038d187618380230712582c34085c500a6053c30f81c787b2008c6a688e31bc634546d481c71b91014e30e8b5b17362d3c5bb8b8b00a62ffa30ec61d169a2e643ed8ba516ea2e243e4895e85df232c074c699059207a4ac482ef0df23abc21587790ed60a9c074824a8d33562416481e90d320bbc1fa8441107e05ec04b86c305224da413386b30c7207a4164809705220a4c17c88a10ac2042c0c495f7261a3f8c3c8857b07520b5478448a1815e0b5cb498fe284cf1f0ca3f82672c7a15d42eb95f51e0e5c32359c2ef0d323414450863902f6337c16481e9088220fc17c877f02164c342bd83d90302227c35948a1859207a418a84408d870b240f4869905de0fd4220883f05f21b0c3bc8314913f271c5a147fba1c209dc85846c38c72025c32695df032a01dc040807d1ce24c3470286e505d60aa4361873d0e6e1a02372c63903125bfa34cd5890d320b240f484411d5e1b9414a93688dcb3abc04b84af04ca0a5c746469985de0dac0bd883f284e524434c43c187b20f02177c2c903d2594c984843b02a707a463d82ef0102) (q (ReplayFast.packedGroup 6 0x74c3b592572f11262e4c580c5008608140d9840d014622e202ac0550e6526562b0804313290b7616e898a932b56b434586a30f21264e1e680671b0926362b0886990d213ca4c5c98516a60f145b54989865a0c849ef4985879e0edc5ad49818d1a122435a968091bb588c392488d94422aea2c0cf2d0b011f5e3eb8afb07b22a5a3ebc7d715fa5b8464c8ad28faf20542f141a190be11cc0d045e3973e36240ab8067182236241e98cdb07b2055c05c92e71b12055c0058d191bce0eb457c44c1a3b21edc61d42a594fa0a921dcd54b11ba02d4439827726b1055e5cf8ddd07a6336c1ec8981130a0e246fc81ed1a0a13047478de9182634640d2942925f6178c3eb888d0376046c8c4819702ae00e41dc4985930a211c6f249859302336c6f2846d2bf64a9c4eb87a715f2536c6084981878635424bfc3f324e125f62168eae92f7181c300860d012a56544bcc175032d2326952832508790d3646483e5069925ce203862f12e3101c908496f801a029c249941492d71774040935e92bf00b4134826d1cd12566b3380970df1254e07c8174929f18ac408493f9c962f9a49ac30f1fea495497b49339902287a33fced924c50b3e66d82b318550056308801480db279c552806d1589021e37391ef24950056b2680148033299cb8e4015859e081440592b9108e121c92886690cd619b400c8439085e00543f2816d04d60ec200ac9cf217a40a40018d4120de0e646a58c5104b60914b999015002a57d200cc80b090e19ac334866d1266273c09a8431108e211441d9589127e00640438577989a0f0c5934087890e19ac4e781350cd2010c167800b0aee021c337c00d28f242d2043c00b0bf204d492882cf247201240f180ff0cde12d405c8af718a6171408d91fd0dd20a7200cc80b090e19ac334866d1266273c09a843124a2010c422883b2b120b3c043800b0aee3d341198019001a19fc9f5457781ee00347588e190aed021e49f85f91016121c33586690cda24cc4e78135086249440218847108a20ec91c894f01ee460c056800d126a021a4a7c29d021a12d407f979f28f224d62a18be4853b24d414e9166927f121c33586690cda24cc4e7813524a2010c4058847108a56241679239040a4ccc0b6802324ca02bc056979f009203dc25a8d390aee0054319810d126a0a748ac493584d209dc8994933901608143f291ed02da09ac09a84312ac1249683b97711f8521ae3f297272a510b3eac48e8506422494021868b059e1aa4215886a924b010c34582cf0cd61aa421a84371247273c09a45918fca164245fcdf10d5a58dc0cb486ba62a47b2176ca1d00ce27d2160c00d283e460c70c93bb012a05e40e94255822e0e9c73382ec847f10ac8b94075978633641f78ca280e71be404b804901ae410c16b80af0056011418780eb01fe01d403982771d163e8c7e58f3b2152485c0388cbf02d2002c1c790a280e70c3c37c8097015e01140159043215a433c7a28fa521aa0134245823f00e621ac45f841d1846309c29882c0847f42b411f82550566422485f8cdb052610dc3c94075861e09e41398e8b1fba3eac8af8f6b0d3601342458075228e10dc8b941fdac5a07f203ac169049e58ac03a491995162aec5598abd00ce2a723b9c773188d243e37e81c68cff19fc06180eb17c924261ec8d4c91e323c40108b9891e30084a13863987b230320d6c6390359112631c8448877318e41dc416d8c7205b214fc639053d238e31c90a4919718e4b8448c38c7255fa460c6391b2d152631c8548917318e4a1c48a18c7257ba44cc6392c05030e31c80c2912f18e4a4648958c724fa2443c63926c1097631c825c90db18e44b5481d8c7231f23fac63911291f9e31c8c068fb718e49b647338c724e0a386c6392b8d1b9631c918a8d9f18e436746e38c724c8a36cc63917e11b0e31c9460872f18e41cb46b38c721cca34cc6390fcd1a5e31c93ee8d2b18e49c841a78c72069a343c6392be11a0e31c95ce8d0318e49f646458c7255e2317c6392a65189631c8a348c3b18e4b7d46098c725a8a2f9c6392d15172631c96508b4b18e4a0e45a38c72568a23bc63908ed159631c92da89f718e486344c98c7213221a3c639068d134e31c91e0895318e425444938c723812223c63927350df631c930c863b18e499c43038c724b62177c63926010bae31c9298853718e490742578c7224d20f4c63923b5071e31c8686805318e4014417180160eb41ec8b4880430b0c0108b29004207bc0b89725113215949d78a5d108e2dfc3918b9f0566457c5c0851b171105c601081ef02e22124220840103de53c40bd848d00922e8c5c08b130e1a18241fd84d282e3008403e81ef0dce40e401082b3173d0086010886507b6071c1b5848d004601240f7964f1fee211c91e85d91346154ca4e81e904ae0a6ca5b85150b8a0bac0b8942717f105c61ed836b004652dc08f83d30786336c1c18d19029605c469883f717e50bae01188470ae60bac4848bf5078657ec69942eb8b4a21b45fd429b85d60a6c57342eb85662be214dc29b2a022b7a14dc70b15c22bbc395861a84af07a4010886503de48f42ec8ff72c9e123401180491b820fd41e18acb1aaa242469a41e9804221941ed848d03de48f42ec8ff71346154c0e3964f06d6008c0248aaf023e52dca138492804312340e3802307b2) (ReplayFast.packedGroup 6 0x43bc24884890f4a3d9223bc5db1c06157426187350c521cbc3ba876b23d61be42b586af24ae24dc23b81c691c323841108e6b0c52293c4e3911f15220f6457149c7844239ac52789e9079e0f645af485b90b6358a48bc62927ee1cf46cd878123d6011446648e18442035c0b382279b6a212439e81f11c79088647083d913de035c314855d1092447ca789615058a2c4c4f38917295a0dac11388fd056245941108523138d245e4f1883d13ce02d45d28b4d16b21f2448b49ef96d20f3c47049e791c20f645c448e1949e373447089e7149e48d24f4cb77079a35924f3c629149e58546d548e18c52293c470911f24692386527855d11c22bfa4f1c849058a0fec21e838304a12386291848501ae28ac64d483daaee276c6d185ad0aba20f4314808d11c12786031802893b7276c31492e1149e14fa4edc41d149e13ea4ead1c529b109461288b3f04a2293c4e6c3d517450946527825093970e94481813f022a558a4e3d3e115211b7e36f82f892bb1b044ae49c194a227a24dec9bd212609e489349bd84da09c485f49bb875259b24adc39109f20e4a49dc93b1cd209dc73c493b84e609e4766492d896a12c49dd85bd241913d652b8aeb09e924ae7c887f71f1d08f611e8b28920b486403f847e91c3195c831865c915f0dfc54c489d879a2c4a377c06b282100062a8873d00021bbc3c9c8491086152e27d853f949a2da227dc3cf246913d649d8ad489930b6443b436984e63c6a04ec09d22bd07fe25d81ff029e091c12d9080843f0e4c16c839083ff053c25d8f3d048a3cda068c0d104ee09e479d40d19ed609cc7a2409d84f242a2047c4c30e3213ea000c5510e7a09fc04780d305220a5406480d1013a13d4321874b0412152c37b8d1709921e4c2678a4f0f8e18a471e84c31b3659e438c85ab0b7e16f423e84fb10921de446081c7074e124c0f895ff06d200ac099826f06d6063c3268b450a7e000410f81ff113a26041399082913b09cc845421f843e09cc8628f430842122c62b421f84e643320ffc64303fe087c3d2c2731e7d087e4c08489043e3d1a000c74b0c8613d42a8873d052209fc0478793099e1f1c2d585bf0b7a38f4064854b1b361de4069884903e20a5404e8d170e321bdc1048629098613ec1d3836901a2124c01584c9149e11f446081c72bfe04cc137836b031e59e45a2853f0f4a09cc00047a584e6432a29fc53f000a256c8ae86d522a914fe326853f21ee43ec4c090fe8a7f14fc8ab90ab22d229d49bc453f83fe3d944c08f6c83ff07fc24888af120a14fa3c9c0c901591326064827f011e152c37b873d01a6034404e84c90d731c64056454b823a02b40229454899309942648843109202b4132855104121f1c3148e3d098616f423e81f109f623040e383a709261e9495787c289931544900854b1b361e4c3ca87250fca18ac920967288ef1ed444e408f8aa209fc39e809d011e345c3c9884910860b72047c0c901a2082402196a7092618a4264847724ae17ca000c27f0522032404e873d0aa21d2c86b908521521ae413b90d50ef2434c7ba868d13761b5c495892d116a2384b2195b1011e0004bba93049377123c0ba808e8ddf144428785ab299908060338b1e81231bbc0488200935b2da40338d82935716b4b5249a38b4e5c42487c6bb121d0e0628b919a84230e0410883c3076e2cca4d0c84f1fa5267e52a806713f11ace17795db0d6526763d187f090df060c0fd425990de096412990a2820b063c08281f8932f1f441b4425984b221ba4c9c2ef2d8903963a585310a4a03944c9499586f20f344a749939dc614946b349859bba3b8c6b544d1a00a3ff47ca8f2509a23ffa4b1cf5f21e244d4b59912c920f0f3454d485b879a2dd2175c2eb083500be0178f0e83431f240a889630342259220fcf8114190ca639e8edc835f06bc547421196620f3465440c584ca06cc45c40bfa2e2458c3ac916a80ab02fc1ec8054817f509c5b483cf00a9026e354923680ab01542f180bf2f66509c062899317362e9c5b582110bf618b45c9809b083e2d3c8e787c907ca529a108c0bf2f66031402a942713262e9c2f1821101371ca4395809a842302fcbd980c500aa509c4c98b6b0bc6081405180a5056e1a041088329090e19a433586af10b61d22194d175119a03f467989848423190435492370e3e3c4442c81b31309031605f97b32b1202fc062863106520844a13836f876e0fc2108d42706de2d9410883d3196108461b79427017e18c4062821106531f940d983b306522032204c1b307660ec4204913c86df509c0338b68818b241c05f8631018a0dbc40790eb101a0ca44c597051a2d262e0d9840d2a510dbea06800f17ba1f940d9840d101a0dbc1d740bfa84e010c05f494f83ae2e1c2908b7083af14dc2928b6e817f01544268631017e5bb442940bf83ae015405f8852842359a45b240bfab5a07942af86310cb216bc10284f30df6253c305959f1be20ca40e993df017e1cca0ebc05524ae3f3c42941ab842206ac3ad81d682b719cc26284a880ab056c02a43138c6248e434586fb19e1056e318871b0ac248e437d86111021015616380c50ac2081418981e302b6042c02a899686272654189898b079a019c1ec8d8486270794afe85af0625265e2b080c50086074c91c95ad2dc90c4e062856103ca545c18993af0c52)))) (q (q (ReplayFast.packedGroup 6 0x382268c4d1200520f649789350f021d4240dcf2704da3c922cdc59b00ce2cfa2cdc59b0bc319f442287ec8b37166c775867c8b3719f40ef846102f6166c41f88450fda019c48c8b19165e17845a0459b8cfa077c23082c50802472a230c67d0b36002c2308cd48b37166c30bc0dd2ef605ea2cdc67d02f6035c0058b3b07b20f0c66b8cad2a0a250a1dfc67d058a20fc20191ca82f719f451683bf2a5e166c0bd81e300921fb4005888d1232185c2e783d910272c1c5a194bf165d1fb64098b3a877f28b42cd817b077e20fc59f87ed10270f6466b47ed8092019c00583d911190efe2cd82c902f601242208445071e002c1f983be8b370b24024802103de21242cd838f18110f1e40683c710151f261f2842511aa2364921928329ea3e123d2d07904f240223cbc3e725f6235492e46ef92be553447046dd8a6214f429b8525166e27dc59a92dd16711a5e22c92892b1e37bc3d884c5038d185630a972881b306bc4a680d88bdf21449dd45eb82920f9c21288c711aa235c2f79243111250c440d430382a20c0a2f4c7531301056e335815a8bcf101c99e4449841211222e5c2f7114d1176207845c856b010c15a40bb8176326a2aec16312e1148e74288be86530b1c194450187a6204a27dc9a72015126e1628500892b1e8c4dd447b8412243a23bc49b004104f609e82f88887110c17c4469880e58fc14d83af0fde0b9c0e343e184161e7c0e3436985f21a5a0a2c52102890ad617b91fe8447101c44a42218af63c220e7c0d9052e06bc1e680dd039e15441108a9515262a44228852f2b9108860e7855101b20a5c0d7841d01ba0884a1586ef10b5073e06c8297079a03740e7822317d22a645c083cd16ea12fc28e87d90c6e0f3423a85d100d64bc444e942b0ae649e424a8e1111d602cc5a6891103464f12111c1cf052e035c20e82b503e24fc41e680dd1702036414b81af083a03741118b0b05770f9c6c942238a3a41b41e6949f25e2088c5869064856b0f3415a82bb1532036414b81af079a107406e923507e22e0442d949d07c211441b4919508262d3215dc3cd17210ad61e68b91039e036414b81af079a107406e92351702216c315949d0fca114415a8380839f0f345c440d9879e06bc97c95150ac64d6c14b83cd01ba2e0c5c984691716147415d972f1536172c06c919707c20f94210916516b62d3cab0827f266d03661e681cf1f66104c2068b4f16b6570c1ba814b271a23144b280d927390aee1e68b8b083a2fbc1f380b5232e3ecc144916505762caa234c1af17d50e062288380852f06bc14b846919d62272234c3cd14050a5e1e6841d14060a5c5ba935b09f50a5e1e680dd035e3fac2b49201285606f420e8297122a2e2214bc3cd170211442428517058e0a5a1e3c7e10d290ad640782b50f06456a1ddc447101d0da61f282b52b710c0e18185e90bce50a2181c6370f92217c7a5429788d2466a128d671096a1b742b24227a9ae30720d7c843035d08861e68b8101bb037452789db150a07361ec8a02835f107427d40dd84425e442ae80dd149e20f411082272b6a57f42d793af01ae4a8404581ae820f4a8416e40dd949e20f411082272b6a041c397829701ba073412881070442293c41e82272b6a035c2ae808b000a0f3c3cb4297949e157441e8221044e56d408380dd039a094414b80d701161cbc00283d906050a5e06b89e90f2e2b5c035943a84a31574261921b0a1e16ac3ba8e02835f094414b81af000a0c0c54183c70a46348214bc3cd07762d545ab94d5151909466bc89e90a4600140d7806b120d037606e81cd0442293c11380d70aba0b740d9840d03b6477c8e885af02be1a04701862f052e1fb4153876b27fa047435786fa8363494c79d40dd949e20f411082272b6a073408380d70116010c02280dd0e5e0da478e40dd8442293c41e82272b6a035c083808b0aba073416e840d281e16bc70197910362001406880dd0ed61de47b28f6d1ed213dc2448d79079e356a0d8c221149e089c41e95b50e5e041e2ae85d90bd611ec08385eb23de07341108a4f107a089cada80d70aba06c43b5973904a213bc45d84b4852f098416e42518d025d4416e41b1820e17ac0e68221149e089c06b855d0f1e047439b8731040a06c423b8297018906c6314863b098e13cc22d888705b9041e2f591ef0bb207341108a4f107a089cada80d70c52157431d878104a21e9423d80a7098e06c469c84f3278a116c91c810688f7003c23d48e1805a09a41388ecc8bd747bc0e68221149e20f411395b50c5209443bc878701ae494408e80410bd65b7ca29860b278a0e423d2c57508b224b223dc013002211ea0d7c1af00d62a0c5af47979af2148c4f440f1807203c20e6c0d7039a51e2397c0d713820f343cb4477a9b21be20e6ca4f107a088411395b504a207340e481cf01ae003c23b855d29b2507c022872f12b60ec413786fa8e5f08841138a4f05b9041e1c8810686072d8c2918b5e839b094411081c9039e035c007827f0532004c0e68477149e20f411395b50c521574a6c941f008a0c0c61284f30f1e028443b821f28a50c0e39784f30e32495418182d928b51cbe26480a088ef174c23b948304a111de06b9478844f079ca78422191c2088406b822709861574735800108ee4cbc2ed8e030c5251e48c180450086245c27988090ef2) (ReplayFast.packedGroup 6 0x91482843c5a4a20f12242d051202a090c79843c591621194122d015048a41ba1a1c02f0c2210d421c802f002a024416182c5085e0f14922832706be326c61e83431ea21fdc82a4343890a0d141a143c58ade005491c859908ca414482d9061202a41dc7e183450afe0f1461f8c891de6164a1e2d23907b20f142eb8c3718c2312a2ebc5931de62c6a2ccd6531c0e2a8c66d8cfb185915be17b92452b3e286a242d01508cb5c0400140b7850209fc7cf402f9862133c2cc827f050202441618439086a025c25389530056011405b8485062200bc0a78286805f1194017900288cb09e479290051fe23ff4ae286932dc502de1618599094e011421c843501c2025ca0f8953186202dc13f828101220b1437381ff0bae15bca2b85ab08ca2b6c647802f01722b3479245d79ffe09e483443bfa2f6183a1ccc5b50b6215ec4f040638b5616bc031402f861a09e47ce90751e624184017901486233fe413c9050850f3fc41218f24816f02dc423823c82230f6459440b781220b0c1628439086a38ac055c14d0dcd024616182c5087210d413d8287050a04441df8091073202dc07080ab01323b2c188871701d303a41388279212d03a6897826d21a902de1428091077e0444143827b05860b142178439016e10e41cc84352ca6148c250868b0cd200541df82c501d10e6604883bf02220a14143827b05860b1421784390bae3ae405bd66b1a8240a4b9980031f3a0e6405b80430e2202ac04c83108123044413d8439125e0a1c36c842f00360efc088828504f60b0c1628439086a48e4b6580912ca6148c250868b0cd21bd4074d6c72bea1774467832701d11bd6142828711fe51445ed94571cf615bc37d4091a472133c75c966b1a8240a4b9980031f3a41841cc80908db30efc16285d7002a212a048d06f012222cc39645d7822209ec2cc43bf822209ec21c892f086a10e416181111082175c61893af077e48e418486290c760b0c24386f5001a19a411943bf832e0efcb2985230cd246022ebc2c32d8e05369d780ac8223044416182c5087202b400696f71d6205340209621027615d439380f3033e19a449482331bfe002c9aa414d858602b4b7b84ef001a0444a5d964d04f60b1421c843518f2586440984b509560cf419a825f10025004352879f0e4e584c379884b251e08ca088c435087204442ee820705860b142eb888d2bea22f43d788a302991b2e1368e36829b4ebc0058eb109de13a42ee84b10b622254494871d2b2205349aa45d78d821b2a088c27b058a10e46e988132d8e04442ed85d7045f00c4319419f815a029c2788095238a1ff48a64111886a10e40cb8207058a10bc446819f2c2608bc088801510021fcc25584a10db2222244ec6a9008e1a2a44ac5dd09d213bc27084f1096225ec2db84a922991b2e51e86cb09d213bc258488d825e067ca28977f0b765c321dfc63b0bb60efc0979451244a5c32444c6690cea08b43244813a04e09b4b2690008deb005491c827b0586184402184872b1219ac3368c610fe23ac405380232c424714016827102551bbe0f780ac8d67197c32e85ad2c65185e0f7950d004117860f78021108211122cdc7230dea4bf43b344bb81ba02b457989ce893b55d487644998c561504bce4461ac264a421dfc08b00ae23a46c382328563126401042a3985a08fe1ec8b1882f712ec61540118c2e004202dc6f71f31004633e801100b608fc15180cf2ac20eac158859b08c205ec06b82f903e63ac4056913d0e321c4c27786b3077d0a8e33e801105620a8c13342b185620044229c13508a609cc134954d1fe5114e80d826d2a9a3fd21dfc7ed11ca204a158c2c50cf9099e218897c80b7016c13382a3002219f4162907c80b7016c201867c8547553411f405b847e553415880110cfa0b142fe83bf02f6035c2cd801108c219f416282a701260a8c02d80d50dde08fc03096292d0e1b248d2884526621104b96838e877f19f4230859b058a08fc008817b0eda1cec39e8809179e149c5df8ca107de332a158c67d00220ac41629116856309a41399094847f004433e82c52b121be2008c67d08c20ac4a7c801108a60efc2cd809722f60b149cf914f047e2f3a158c67d058a5624008867d08a60efc2cd8461229e025ca598075047f118433e817b01ae02b4053889f255e02e2008c17b0cfa30ac158845300220fd42158427047e09e4a7c90b288a712742298c2a893b12bc33e44538cfa0044aa683bf093a0a4c3b5876f0ed2114c326449d8cfa0044aa6849d0f0210dc3bc817b01ae21c4125449d8dee273c0bd846101ae127413d85e10f2a1d8627480ac8bc3035c0069604893b19f4008954d077e12740c7843304691276936867c802319f4162801081c300e40208196802305ec06b9701077e166c33e817b01ae0044070849d087a20fc2f0811d015a4abc409449d82f6035c33e80e108060fd413340118cfa1bdc2c2801084cf52442cd846116622c1c597938b168500461df859b08c219f40bd80d705f24cc421e883f0ef21dfc2f08813002202b4316876127324c0c030849d04ce3b5487c88e48ec3306c5d48c2f0ec22ca2008c5d70dee003c00892af1a2e55d449888dc9027118433e80230172334c2e3881281c30b1442294ad01c10efe230859b077e33542308aa090bf309c60d8ba920422a8a070c0971a2e)) (q (ReplayFast.packedGroup 6 0xcf421b800f0b3e030c27884ef14c2008c086cf4f244d030e007859f0ef243bc422883f050e009c19e8383086e10ac19d80b7234a55d49f5926505ea08ccab0835914c213ac4a480230476489a013c287016e003c4af85fd0b3e030c2158337021a20fc4228779004e55d41fa8b1d06ba002c8438c8e804f028c38981d7004d043614380c308560cdc007804112be17f42cf816d021a075e1d081c1873e498a086c049001e0104061842b15ea167c2fe895f02da10c414380b7038259bc9ea8b1c8187003c020828712be17f42cf80c308760e0c19183ab021a0d140b680a32de2498c3fe96130a065e6c87789350496093412095f51fe104361d5800f08760e0c41f884505fe5a7c45640c3801e0104143859f086e110c4e185970185009e4ce8026818701240078041086e2bd414389c3088603fc404811b12be17f42cf810d02da0704061416d868a1c8c3fe9664821b167c00783450092010421b8af5050e270c19b844301fe202407580f7023602dc4af85fd05c2030c3fe8af10a9213bc944873302da4a142e280630d820432061c59f001e0d1405b87232c2613bc94480c3250a4a442e2810da1de1ba40eb810d191d075e8fe81d700fa3252143c287016e0124007859f0022114c218842f24be5d6c1a1442f8b3e003c1438011068a012405b845308622984217883b086a2a8466a443580163352217c0112cde212c505866107820f64954800b16750d1640284f10e450d0e4af85fd252e04fc92f81130382498c18dc66110950a1e024800f05ee0914127c43708a5091617b890324c20e9211bce5504f238da10eca63017227ea0e6cf8b04e23d6a0a6c0350bd100be01785830a522e1a05bc841004102ae8eb95070d0102467268e270afe3972007c2c3046e5c0405582c5016e3774007800b1a31003e21a8439043a0c4404882c50586003c05580b7029a073421782791ff60d147f8421d846e0b14161800f015602dc0a68ddd012210e421a86f7043a4a1c41d85e2846f0b14161800f015602dc0a68ddd0a2a02442178439086a000c0e6821d2c9a08dc3d582ab128a138400442379036403c1278286843b38ac1a18b5d00161f5c45588b0829b3774b81821c816f02ac007851501220b0c162842f087210d405b801510760534497880510021ff411b821d08ca1c5412285990a7a31ba122c92f09de0c6c6ba8485096a1eac15587490d8a09142584485925e13bc18d92471c1e1afc15587ab096609162d385a92b2a0cf46154237886a10e405b8015029a24bc400831b0ffa2014007851501220b0c162842f1c5658743d692471c1e1a749db97170d7e0aac3d584b30b4e3bccaca833d255226d417f8cae829b02dc21a84390122003c00a814d058a0b0c055828104fe20ec11b8245090a07344008e2b24961eb49448d751b8e14f405c802e890b145410e94bd18fe14f450c42458a5214943958a80846f0a0421c800f016e00540a680ab01220b0c21a907520a6396c80b8e59200a201440087fd046e56545308632829b1d3c001828104f2401205bc0ab001e14541618439048a1d3c3848003016e0534104828104fe036c294853d1e66372401c8904848b02ac007809105860b1421c8435048a1214294853d0a76148c2c9cc6f1aea31fa291c43508720b14048800f0a2a0734b098593248e148a2c9c0ab1b520f645b84485886a10e41618091001e02ac2428599039a1eb42c9459988ca2852242c43508720b141618091001e02ac24282448a4738ac91c8b5d09691216161800f015605346ba83d9005d091610e8723039b414480a8245090a08dcb1d9002829b29fc29885250a6e29c453b8d7514d102ae007809105860b1421c8435108e15bc0a68523039a288c05585988a471d3c38587590e12000c5388281275e1b9c838414d858a15bc423800f0a2a10e40a687090006148c140827f2e550536162856f001e02441618439086a053429d86e718e616661228593ac9a38aa291c5290a6a14ec6d044658a6e14ec50e421d843a377463b85351439107e66b853d145d066e0cd85210a6e33120cdccb90a4a32d2017c58313fd003e01784392c9a5bdc00782810941003e21a843905860244017819b2c9a02b4b7b84e1001a4eec2328041083e00ac00784ef085e164c29182ab2a7e49522c9c0d520be404463c8fff209a3e6c835869b046e339a20fc0051aea107c287852384fe1286812826d1ffd107e081833d074a107a232c2c3033600349dd802f015a13bc27084f12dee5934048842f0872129ca3c82ab020611948fb850d247616ac7c092850cb218ca232c02f058651e4048842f094e0aac08187290ad610e447180a72dee066c00693bb000a02b427784f12c9a1c141628435055a12844528595074a008c66d876312824a0ca54841f029a28a45e192ad1989107e91d841e833700bc04882c3058a10bc21c84350686038425380a728f202b4b7b82ab098e13bc0818a8708ca12847568197217225142ee84b10b7e066a250c1030ad603cc19e84a10b6a16cc2bc860512de17b2250c6f1015a13c40cf95950cd2208c3a44465898e47dc28690b911fd0f164239613248d0d0e5ae889d032d00be0178439058611940488435005e10e41a19589078a148c250868b0d4609122b7c6431082055a1e2c343005e02441618439086a0f1445d94d8848b) (q (ReplayFast.packedGroup 6 0x2f4391931b004201244008027048a1bdc43f87210082119c12f843482db02f451e8723036e02b49f5816d095e1bdc43f82c310ca1c84020869d08ce220c319416d817a1c8c056804924ca07442fe895f041e20143fe8801004e05b45788a6103c60114086420f9d5e074600780ad01fa1d4205ed37b036e033c8d2957503a202b416480bd2c72009c75741d18dee21fc0e380410d4a030a05ec0cf015a0b240db92650bfa257c75780270efe078c05e843b02160b5c1fb81d10186399c11741b7841e033c0db80ad2c9a1a9439286f7059210ba0dbc20f015a0b24b2681b700824ffc43f8eaf059210dcb2c41b7841e033caba91a5015a593493282f3036e0a1c10780ad05925934217ceaf086e3d02143c20f019e46949f58383046602b416484772aea5934024937b0dee52cca1381c70d3a19343f4866507b22ac461f8c9f075a2eea0dbc2c908ee5934024838f0022002cb138fe306a20a1c1d384690d3a19340db4287850e3aba107cc310e465934056820f01fe492c21784af0dee21fc43287210082119c1258632885f30c4b2680ad041e03fc7a0420f947a491c61887232c9a02b421c8865085e114c220859b1d5e03ac2a786f710fe143c5a2872100820a4c35284670c9a008c59490f3017209cc10790d888a710dc9fd442f885e10e6618964d085212bc7a0442f98621c8cb2680ad10ca10bc21b8801021602f49ff82d7008a3ef425a844d10120a443268632885f1c8c00d8a3d2c9a4fac056844101d63abc37b92550e421d243f286a5055220345b6823285e70bcc1c1899a85e700441798fe282a706c4139815287b73a041398ed68743401c139903e86bb0cec7f1801082a7054c79d42419f9609a47e44171805a09b474040dfa9fa21a2013c00f0b3e17f44af80271002067c3bc824102e219e48d2947f09e213bc1a280df01460d742c3831d0662017e11e908700be3ad21aec19f0482167c013880102e251fc00791a509e213bc1a280df014a1de487781031152163c2d585ad0d9a08f4044824b06b610dc4a84345826e430206fc24102e2067c2cf877f001e009c40091a509c21cd4277947f0ef2202441f8849068a25fc0f980de86b7096c26540df801e00349dd824b2b5619949dd84b501be286428f8a14868b469433a867312be17f43f88343953e498a120c59f033e20fc42480270d4a2004007895f0bfa1f0c3df849d0f3a1e7c278926303ae5654137842b07562a7a0ebc0490636002c05c8b130d0a2e920b8c00f0b3e067c013880112be17f40b8822f0f6a09040eb86e48483167c0138801033e2124120831b9bbe0f645cc42418b3e009c400819f107e003c2fe895f02e208bc12086a50e4a01243d3800b0e0a15b418d85f12b750c6e1ed96d929223ca2120c0ad0f6a15ac372422f8d4a55aca3e92632ae905c6007859f033e1dfc40487791092009c4af85fd0bf618340b89595015a13bc860822f03e6114a117c6a50e260f8445487b5066a1b946a3835a82e3003c2cf819f0efe202441f8849004e1a9408188010f4e17f4382822f0e4a4d3c02481710482377c6f08c0b0c421f643fc895724863df4689897f17a2352a120c0950c1a182c2fd852b0a3202bc84d96df0b56142c6cf41719b7e36e46e08bfb02e22b9a117c19f0b3e009c0818801001e075c37287b508a610c4bb341d793be0f644c3419f8b3e009c3528801001e257c2fe818d0e46584c1e281d7033e4774343973a833f003c2cf802710021c8c27488090bfa257c35283c5012a13bca0086f3068a040c877819f0bc64d3cb9d8403106a16b42c796f106560eaa0ebc00f0b3e009c400872309d2202427794010de6584c1a2810312be17f4aca973b136e22a42c7884b23ba16ac2d690ef2d0e20d40cf843108563774a268932833f1d7c3a98342804f003c4af85fd0b3e009c0eb834504820d641ae83a1015a13a42778a87085e067c053869d0e3a4714877831b067a060c25a822e885f02b427484ef00720104a2c833d074a10bc51b86e6885f003c877953d09550e861ae82410b3e003c0eb802712be17f4070819f001e0d7412080e10b3e075c1a2802712be17f41d087fd0e3a504a1d0c345074256548e289788743003c21d882507ea51121aec00f0482167c0eb8345004e257c2fe842f08760d74aca860d104a1ff41e2944507420cdc229442f804e0d640f943c5868a21648a687210ffa498a1aec33d08a50d66120859f03ae009c14d4343a13a09b4857429b801e0d14423872309d2093c2778c3b078a43bc0068eb10499093e0f695ec849b0914b1093bb067a12d42554241886e167c00781d7068a009c4af85fd015a3ac42778241071209343fe959514c20432126c027001e09041c4800d27760e0c2cf80ad09de13a4758856b086e10ac0eb834512be584c11992470c9a043452d8a61063a212c7678502821b008cb10810c8483003c12741d7801e075c21b845303ae10dc215859f001e009c05684f1001a1de4422883f10920e241c193bb04962ca42818665075602e41918a6083af167c013800f015a1c4c38c84ef09e215ac422883f1092257c2fe81d7067a0cdcaca899d05360e8421d81f302ee061c5438eb50c65075e0568011048a0e945438ead283d030e19e83a50021009e007859f050e009c19e843701860d14530802309d60432061c287004e) (ReplayFast.packedGroup 6 0x9ec1b6801109ea09f43c1877d058e19b435286a70d521c6406181b7066e2c74099938104c20dcc30e862f2e7e01647c08c62826f0b1c35c82c502f209ec37b836d002203cc27a876f0efa1e0401e82c72e361c940c586750d9a16b42e085b300fe255410c8649092a0e9c2dc407f826e22a4957862d033a1a2c860807f066a09549c084dc83170b140bc82090dee00f4392836d00221b940c5821905c20b720c5c17904121bdc01e87250dca15e4162836d002203cc16383e10f3a59342789595066905e616284f5058e00f43c0877d03fe10bc07983732c9a1e0c3b780ad001a0374389871909e213bc1a2826f0082507c46694bd08720b0443795e1031605e400184b12a42565423c82ab110e0baa21cc43900a6080221cc4b50942204c17f881b04b6284a217c36d002107fe163856a807b100c21783cd007a10e40ff8b28862307e418844398e3618c47c4880b0c22303c4de442f858e00f40b782c508061c6c2178f890f1607fc1008313062110be9c982c702de0b1421781f71032106c825442f858e05bc16289ac83ff1c6c163878b0f0e0c4c4de827b012e05d40ff431380860c4a201c2c701590ee619b801082df0374056403d858a0dcc63182c506da00441b984f525be100c6bf82c5058e29645b4803d1086037431584a5234635b45f683b91aed00f61628b690c3e0b1c52c8d83135a171c01e81f717da358cb90816f106e52fc6c84403858a0dcc67c416f815a0384758816f1f1244221b6c3d306d90ffe4d681f6840307dc1008c5e86c727047bc4247a1ba42341238f4885ff5c1c29c9698859307dca3541ef8a4e2c920c6c65f01fa02b209ec09704fa20c48f8917a803f063409e970f003e04f421984270d6504f6164818d027a121c33580ad03de11dc49142c9831a0b2430b80ac85930bfc00f418d827a06342438363039a0b221b1c01f031a121c17fc13d086623dc49742c985620634243813d02390ac60f782b0839b47bcb3b80a50072099a0c6c18d0abe18a409e81cd003e18fc1648427086623dc32d8edf0b4e16b42d79713125e59dc8f7808b01ba3a14ac480bb06420bfc03642c9831a04f4164855f06735c0421142c9831a157c8f79677027a022c133c01901a10636314813d003e5e8432e85a70b5a10cc2148ee9105e183437d86af23aa1be209ec01f017a59dc06e818d10ae59bc12681ef027a4a6c35495eb071e0994bd085ad1dd23ac417a96210675099627480bc849b02f431484e90cb9063605e80dd003e1a9409e958d19325cea09ed02b0852063491b88c2803f04f400f80bd0b5a144a00fc01f080610f413382650499099e10286ad0d310936201843d049a04f42d687d10f9e16cc6fb863f11ee02b40068a9f0c525e84706823309b656ac307882b0555073631593e4803f007c09e87d10f96100c21e8267163a19840e6883084cf100c21e801f04cb3c2c0e6c281082d007e42b8443049a04f42d687d10f9616f4132967701ba47bc2018699087a19ac35786a32bd6022c00f8f0b0502073200fc08b10ae007c0e64265849a02b20e6c4b70399007e132828129f2007c19c93811061093616185e0827b04f40f79517017a0ffa09ec2c9027a099c12683630036105c35686a3015a03748f7808b039b006405dc92b01760732164c2c9085a09341ffc2672cc10b26126813d04ce19b4774863f087a111437c88e107fe07b435694d90d5e3ac417a80ad10ae30ec19c86290cc24712126c24d04cf099c773424d827a1a9405e95eb01ba59dc34e86a90d4e0b24877800d1d6213a412642c9827a1aa435280bd2bd618a438e96771dd237dc05e863f1d6213841178a9f2c42183c1378660827b0b242b58049091a04f21cdc95f06850b261648ee6867334e46bd42c9890e0b2431482670d3210b432e82f389d2105a164c4030dde350a133c2812a2101b6133806c850f1bf437886f884cf2844aad8c44808f10fc007843a805b15d4a15964d008e09c4016809704f6010c102827f12a60e62023c2870aea099c92b8579008e04ac3569228808f15d42bd8047064e050a143c28705e600b41648df104e218142fa881105e600b476d839b1aae0f3c693800f1e190b26179802d24a20b242ba826724ae0ce44d182711dee3b947188edb1e0a382c247816907362b1219cc6110672381a179c043040a09ec04b89cf04fe19acb1b83988593562419082872c9a18142fa86111022440c2ba826724ae0b24095802305b90b26021868b0cd656241908287139e09c401642878c0e18146f94267a4720a1c13385b10b4e49443d784b6850f0a1cb2688e0850f09ac133c26709d20a1c2ac855b05925c0447042c98c0a17d430888110596003c2ba8f0d1e2a27243fb8dd8850f099c2ad85b10b4e494425b846b0005099e2d885a7096658ec25842378aea5a52001c2372c9a000a11bce37046e1b2c016827304ce391211bc23700075c040018e5484cf02b4274857509d6133c30386050c0617d404b828104f605d46f68e4f1c9a38dc72c8a751c7508be2ba84eb0046397c07e81710dee025c1629401283e2722107c64d047907467408e830c1d06de06189c3022a240c00840bdac9a02b405e80f726f600e482181b7053e009a0dbc0bd015a410c07c816dac9a3aba05ed64d015a0b0c0db80bd087a11142578266817b06dc056816d2c72))))) (q (q (q (ReplayFast.packedGroup 6 0x104416496c4811b025c16380a7008a032c094827b04fe1d2c0a6806d012e0b1c0538045015a032c094827b04fe0a0410c82c50e961e2c0468631048e5d4c0fb810709a1032e094827b04fe01b410c82c7058a1e043be92552ea602b40fb813c811b0b1442793271a7a45ea036c219058e0b14065808d03f21e9416380ad00da04a413d877d01960b1410c82c7011a07e409ec4cf09de41948398f350daa4062094c09712a501b63b78129058a0864163808d03f20ab403694bb0f560aac203883c80db100c27787830efa04a41628219058e02340fc881b096a0b1c16289c107920edc00884f900d904a606582c504320b1c04681f900c2016439d962f027a24bc3be87830e321a9c2f7881b096a062c036408d81960864162812900b24e1c20c808d0c1a274a094c0cb058e0b14094860d036602b47c382dc82530b1410c8dd48197086416382c50eea1e2c3c087870252032a0aacc6f276a31a2083c10704f23a22094c06503f624bc13f84a7008a12d426889c10e5e0f3410689f481971e0410c82c7058a00340fd93bb0195041e13c8f9d202a1a3c83740cb9e4a09e4798407f84f23e3a01ec2c52b4a58bc01e82dc80b3086401e82c5109e01fc0658059007a0b1c162810680ff032c03f8059025216d432080610cd216bc2e0970d02be19c416382c50e96105c9dd809704fe1a040228041029a1a7c1c880c2825316fc2d780cb00fe00f403082c7058a1df43c186a72b7a022c1c884f500a63de41b196ad18e904664e78416820f07ec08340cb80b201fc01e8061058e0b1416e9753081a06cc13f83ab07621ae40bc407f858a0b1c030803d00b21aa403f80cb253e0b72065c84f072213d408c407f83f6213c354807f01960466b80912881970554338838b042626241cb82dc80b300f403082c7058a016410c80cb0d52213c0fb905d2cc2206413094d8821f5c041d540cb8196041608780608197086401e8061058e0b143a580cb0d3e1aac427841704fe09ec04b81750299032e10c82c7058a5b5410c8061058e0b1404b81f7014e011435887870f49016610c82c5058e00f413e8105019601843c086a900b25092082c2c507220184082810f858e1ae2082c2c505160a0c13e803d00c21a24163811924721844928958922060c84183816f02ce1d2c427878d036e59840828fe7021e074c8d08f8f091e04a20e9c2710fee11c46ec410f9fde467c8dc810f22fd04a68df910f02523e3a0dbc1b7191e2ee461e94c1190d046613e803d058e0b1420b816f109d032e42781f72cc100f6030803d058a07641c886690cda20dc3ea838b01e619c434a87b9257204643c386b10196210c16380ad2cae080a065c2c703a65b5c065935683a70554334866d0ce21a54163827d051247ec0e980ad001a5cb4480845b0905046603086690cda19c434a82c5007a07641c587b925720e4407988370faa210c3c3878b0eea19ac1639239005a084c881832106220464113815528be11fc0e984ad2e5a12d40068482844f273c20d831310a250d4bd441d9a9ce0e2a038c20904c6264a030c071058e0b043c5816f044e20dc3ba848700c20b142b580ad1d6200341aa81d9139e0bbcb6a841902aa21b452080450df5076675880ad0cf6131417a8703012e129ca0f92af03b10d56aac8992844f01c43c3878b00c20b0416382c5109e00f41c5856b015a00344808631044e47b419283110c1658242494227815a18c40068eb10ad60e2c96f80f3090e080c0aa824723f603a41758029012a131c49784a909e612b40c9822708dd0bae01c8045096a0dbc17f899e848f02b425380a12c11080e056856b2daa07dc54f89cf0006056a0ecd23f06b901c624380610582059c163874b082e0a0413f827b012e02b42538175099e01140a6878900e2438c8df910f234246bc53a8f8e831f01c48718f8f237e3ed488791a1235e036c24584f704724d12038c27921a243647d380711e9105360a682791f1e3ed488791b92a5a46820c6c4e5008a44720a6d0dd21a242347a4820321c5050686482792331018616082c7058a1e043b78487031a018409e856b112e0612030c2c1031a121c16282eb071603cc3c1876f0efa1e04163874b015a133c38d84ef001a05040c2815500c205340c7901c80c30554142828300c208cc36481db03b2181cb96418583ee1d420a6c14d030a0d5480441418f061dbc3c082c7058a09f413f827b012e49549fb8175079607dc7d0905d2caa05020a6c98f06aa268487290d121b2091c0a6435584da258a188d52904fa0eca175c03d00b21df43c08487062250920c6c7830f0203742ed818c85830b1427a8391007a121c17582c106221e04a124311890e1e0c3c0874b04fe09ec37b872509de461c8c68fb1220e464444090c285830b0413f827d05020bac16382c5090e0c443c5968486230b0424380970f1a05bc188884f089610442e0917b14810bae3c3877d090e5a12160c4871379083613c820d04f60d54129823b1ea5083613c826d041a049c1298f5c8433037420141ff87b22c7a0dbcc67079e327a0c5c3b7138105e63f583a9109e105a09bc0412b2a18b4b5a407f86e60ffa02cc03d058e0b143c0876f02f209f437b836d09ea004407981370b5616fc2de85b110660164392818b00fe19d44aa82190c9204ce24a971480b304dc16281790412) (ReplayFast.packedGroup 6 0x77e02485fb0c16045c099802703be25ec1c3838927cd04ce30686010c0e17ec099404f802e02f4314804f09d2093a099c3a70691013e42380b7003e212400b80bd001e04cc02784370452138c2308023071e022c1a8864d05465cf41d0404f816e212400b804f0536003c257843a809f04cc4e58847002e212405e8629003e079c32983592aca1bdc24a8023027e1c7c75183a71092211c37b871f0d4e4a1c05e86290ade02dc31d800f05460acc3d4804e8267211c00b8849017a18a4099833d1386091c0f3865306b21bdc38f96232c41091e09989c3067a005c42388492cde02f4007843b09c655ec69c805b06b104ce21b8383002e211c424966f017a18a405b801f0c7613a4758865905ea169c2d792bb02660d62039c07319ed005e18a801684771fac8bd407384f21fea00bc00f0df2025c00b884712b218c416b80ad074a0cf40394017801e1be411d839d08760e9c1d4809712760b6c1058017022a0104a0f82d7005202dc02480f701d6078c5ec926115ea034416c862d25124a142d68063052651dc11e971f07b215b46ef4017801e10ec49d82db074a0cf410182470bee239c2ca802304ae11dc32a80ad013a4e9c12c870907b245641eb801684b3080c51785291991095e01183a5067a080c0078a0b0e12456400b87ed01720f5a123c33d074a030c007843b12760b6c307864f1096003c21d864f04061fb41238b3f0172019c316807303e5091e37c809712760b6c024802b023a02b441a92af09ce1d1c05c802f013908ee00786f9012e0b6c05089cf22f619ecb5f85cb07f610ec005823b067a0f7c32787ec8477025c9e9820b022a0104a0f910914fa137a11cc66b042d08ae2e78a98844f00b44ea401f9082007a112cc6d0bca2912111c5d50d2e116436d96c884330dec5b442138e9218f4283860e841b012409f42038022336a0fec3cd1fd648040e7800128ce2e545bc8b8507022e320fccd8910b61b441a940518366103416f8449076100d624481ab0eb20a641498fdd1f5642b487e80350476014435b96e3044907661ad825883a70cd45298cda836f1d743ab827321bd063e09f809705ae18b402096d12dce19848ea840f27b1062e024925e82f316b449f415f8d4a49540818992829b1a94400869905de20b20a3cc5f079a2c9a012c03d0595004e1058013004a260a09ec6f30fe1041692f942e81d30ae415b8a5881cb081410486f8811b13a4391404f815a239c93186b0805717042d68175283e0672004c009090e23b4207963f001249a46a48e6f0caa5b143a1873f24f60f841d582812d9e1cec14993150af22aac43b87a72cde117c3f582df229e032c0f580f72c42034419a836b0056251ca3187330182023402783cd01ca2b52027cb69009e0f8c1e78bee809f0f3c5a7402b8196035c04e87eb0c7e13ccb32802b01d2013c082842116ce2d8428d8b62820b0f344eb810501ca4dfc0a3959a820b1f5c568851b159d013e17b8e8b215a43f42458239009d03a66b783cd16fd013e85690fd0d36013c0fe40e5879a3c8498f8bca81970474b0480ac8013103cb1f80090fce152a046c9a9161e275c1f18b4a802f09cc3fd4009ad8a103cb1f8e6f1132168c00b80090b5e02340c38193067a084c9f5845c802f07dc0fd91e72ea50026207963f2d8a39bc2d187eb05be18fc00482130d52117453e91ed2572005c45c85f5262a310c0fa920d06425a82004c40f2d9e5b1439d8e6f2c7e22642d180cb11da1fac3a1863f01d20984004933301fe0b5c057809d008a04140a6898501ca04f46be414d879a36240728b8f027b0ba48ac4105820a04a6157830a820b50f415989848013201400486a729c61fac07f82d720860cec25a83a7089a575c3a682731d8d03a627c895f2e1a1ce2065c0fd0595027604e827704e64352046cdc303e901b652c8d770a523622030c03d04450166b4781550a56287201ec06d2c9a00f403682c72e0100f601e873b00b21ddc145806d058e0b14ac49271011900f6030806d007a016406586111015032e162850105ba13e400840618f1601b416382c52b120184046c2dd062602b2030c06d040a0b1c27c806100b2084c20787eb12dd01b60658781011a0b14082801100da0e2c1b689bc80db041417c808d01961e043c3878b01d201b410c82c7058a05640568eb1001a5b54bc8841310da011417586fb1be9041606587810f1602340368219058e0b14201810502b204a409e8207050608acb6a93c504ae17ec3059608827b0b1c03681050252032c3c08775011a086416282ab08265b52094c385050a0a2404987ab1de6507c17d4105811a032c3ba82c700c219a408280450252233409e82aa8253016404680cb0f02086416382c5025104160308669058e041409ec00d04650416082808d01961e0402c877504320b1c16282ab02531064b6a410581961e043c3878b08061bec02c808d01d21dd410c82c7058a0a240498a410b7a1f1cb6a974305d6029a065c2c7015a01b40828129070a032c0468219058e0b14278871b09de0d1413786df1d62507c0c2804128be02549e2412981960b1400884030e361402082c1050195041e52983350021032e20b808d80da059c163828104fe09ec04b8129019602343c3878926ae063a046c129012e09fc140806d04320b1c162941f011a018402c866b139e)) (q (ReplayFast.packedGroup 6 0x2f427790351f7640fc5308190806700cc00a803301be003c01d8fbb0156019c91c9034815700cc06f826b08c6121a033c0230afe40fc197923f0b0a10ea019c00f00763eec06f8017061e3fd419d80bd09de13a437b80331002040ca0084cf206a40dc81e87790da640e201dc0df001e00ec03380910dee593408a950f022e0cec40080ab2801045e00882ce822b003c06f8067095e0244b2680bd09d20b541048041012e507c01d810b14fa044c2bd926324aa54a411d80b7284202ae11e87790495019e01d80df012e0824007830f00ce010c13594d9009201541ab80ab01e210ec7cc809d0dfe1c0408696210226139c17e410d8c5a04c41d1918481e3025ca6c8049016e09ac021832d2da2470c755813f24c2063c435862d12da263442540ab81be003c187826b008602ac2439239042a3a14231802304ee2492055c00f061e03c406f409d80b63e648e1830e80cf09dc72a403b801e037c086830f095e10ec08a818924aa019c40086a5066251f401d40678072037c04b80a7016e003c086830f095e10ec08a818902360dac1049255015602f400b8065022e318404e80232c4226e40da845d2a52019ca7b816b277e22144788de125f6344a04ec00f021a0c3c05e811501be12bc21d8189022e00e404b80a7016e460c08d836b09d2495427884ef00ca0824944831d250a02242d682a910f2027491d813d0fae37742f192e90eca20ec4bb413d84e61f747ff4117827e4a243b94115801e037c086830f002e543c4389183022a0d7419d82ce822b012405b800f01be12bc21d82090072495405586f7017a2004081940102be075c15480112c360222086c0df001e5934078842b090e381c190866b0d5e273c43b931504d645dc27940f1812e10ecb238f9881bf003c09a964d1e81035602194d9015a026406f40d1864e597204ec7790ed6568437240558c4a0152048d64d002d023e7d68fa90afe3e4a033d755153100d65958067192100be3168a3e802f005c3cf800f005e00d4400808f08760afc2578027080a0fdcabd813d0441023e40083252ad900d6007830f005f003c21b802f017a02b4bcf86f901ee027404b80d1015e011401a8195096a12440ec8c72806b003c00b8431005e02f49f580ad006a211441f80eb03c602dc8a7869f0682259c16c800b00e218e44ba83ed121101c65888b5907da2e7201ac02f001e02f437c8097015e011405680eb2f3e10c400b879f021a1a7c23d92ff0dc100be21b8431002e1e7c105800f099e023c37c82db1276025c08b83a9074e2f64273809d022a03c401a869f08f601c41f085e30d7e1b040db87c7055203ac8c1800d283e034406a86e703ce22a401780b901220bb42948c7e806b003c04e86f9012e10dc0ca810d283e05d406884b5092207645328c711d161a3401a410d801e065404e8437016e01240f180f701a212d424881d918e22c846378aa9175e20842e7816923f903c6007808f0df2005c16d893b022e0ea41d384e717b210dc41f884901e21ca4149873d021a1dc40a781e30f9a002c647414f832a027437c809702ea034425a8c6a81e32114007808f0df2082c00b879f05b624ec08b83a9074e04542738bd908621e4434f92230c120d041f0862d0d820d1415480f101d6099a08ac4c50229045e007808f0df2025c49d82db086e005c3cf820b0142273c939917b0cd619cc08a85fb022e06e412a81c903c6546c0f3800b019605d4068814f0f0a15640ca81d92d060bb20a7c00f01a210dc370819503b215da08ac66b0c1e056c31687be811f005c00788010d4a13c427784e9011e49542fe895f022a498c8a684ff107e4daa08ad255004e003c081843103920a9a047c08f026606cc013408f89d213bc27880170d4a200421b84310416003cb6c940107c21de4424808f12aa51fc1688345003a0cac02788a9004e254440490ef03c6022c1ad82ed191e019c0f7410d9c36421a048c14f2d82090c83f404fa4aa0ea49314017802e02f402785750c5a0244218810d0c82078c2778a610082565494294790c1a500a086c017021a13bc05e410d802e009c08683a924a904360278017017a18b494285a9004e04cc2ba92628123005c05e804f0c5a15d40cc800f0122009c2779285021a16a421d819d073a1e8c1a4410d8c5a165408a832324bd024605e862d04162984020829e809f06640278017001e08a4048843b048a12bc01381df063e0b8cbb04091802e02f427784e109e208a40118199001e04340139255075204cc16a82210c1e5884048410d8856005c05e84ef09c213c41148199001e54dc086813324aa0ea40ea42298332013c00b800f086210dc1148133017a13c427084ef09d2091492a8097075216e42a0824103e6029407b8af5067a091cb5c9263232616dc13a84b30337066c101424784160b942698972848302f40999255075216e404b84e109e219040f1860f0442507c2da8579067a076c9a582f0845310dc0118199009e005c05e800f004e078c27884e1048a3ac4b10833d27ce080c0058b3b14522adc08f82b9048209b47ea41df87ee0ff4b5f419d88760e741fd96be8333005c05e84f1002e077c05e84e10452495404b83a90a82067493185bb033106762da8199809205d4a0f8199086e0672114c0bd09d213bc0ef800f0bfa009c4af84ff1a0a5edc93187fd1339) (q (ReplayFast.packedGroup 6 0x469427884ef0cea19cc3b58df100be257c2fe86a521da51fc1a28131066225440af809301be018415383f509e9057e33c8041283e388415240df8126471415388250fe1017e6f886a504121bdc06580970e4a13a427084f101be057c0db86750ef2037442790ed28fe0b440a78587003a017c18e41b7812e507c06f80dd139e0824020825d11820f8442780490b0a55049ec87b503ad037e10489cf012e01046f8941f036e0974460879b03aa01046f887c3003a0cc42b294ad0926157406f8bcd18c507562bc8df10f6a004476c8097283e01041d193d9009214020dbc2090cea1cdc4ae87bf28fe15d400e8131074629f4154419d81da03e40314155a1b209b4898405980b2055450b853918ed066634e864d06a506560fb8f408323215475741898b422b020c0c7452d0d05eeb3b80ac803302b4b3b91ef003105ae01286f882d3438c139917282b7240c1dc414f886e001a0a1c8bb02e904ee09d8a8702850466106941e820b33d40f840cb8d4a02da039c2ad057248bc039407b819601ec06a80cb000e0414405407b822a0f541e9807b1bf22e8a03dc11907a60ef41ea80cb000e2d640a7838f00f64a9c7618b2a80f7032c00383f30882563403d87c30f8a48f43cf93a11355053e08c80cb000e563403d813f1396531c529411980f6085a082c0cb000e563403d82f90f861f1433a814e81ab001c12640cb820a032c42380d4820b212406a40cb8196524c313807b00ce035606581ed003e008475881050159019e0f3801f0042003c32a843100cd032e03d8217003e00840f680cb01aa10cc08c89cb02b602b48f7808b02d209ec3aa82a282d3007c01081ed004604fc06580d5086604644e580ad23de022c20b84eb24561ef20adc0cb0232202c05e91ef01aa10cc0f6813f018618ac95289cb24aa1eb435e411981aa10cc21680cb03da04fc0f3807b003e008405680dd23de022c3e181190ffe5bdc27084990f8a520454f879f0756294c13d84ab02f504663e180cb003e00840568629101e2edc3f18118829f18ac1dd40d5803e190c0a780bd01ba055c06591ef01aa1e9c0f6813f0046079c03d80210f8a52043cf815b06c20acc0c0916c82b70ae47f284ab22d9053e06a80cb003e008437c80ad0c52444c3e140d58196007c010816b019601ec05e80dd0c523abc37b871f254a4952065c1e700f6007c010800f0caa211c424864f0862085c033c027002e019c06580b78dee1c7a03dc01f004201ec05b80070caa193c06a40b780f61ab4354880b016e045207ac3d9167d02de1e989cc80f703d435280bd2bd61c740b4814f01ea02f435282f90cd219b405b869d0d4e57ac38e807b2cee056a0b4c0f5017a1a9417c86690cda02dc34e86a72bd61c7403d967702d2056c4e54169803e0be4334866d01ea02dc05e86290d4a1a7435395eb0e3a01ec32e85450cb61714b3b91ef0c86055c382802102d1056e0ad838e82d328b49158cbb198e0ae425588ee80f7007c321815700420be400780070ca6195400b843703ce07b44818027004604fc04b8eb102ea12e403d40f5803e008407a800f000e195400b864f08621be40b2c067019503d60c4866b003e008420b80ad097618a40b4801f004202b48f7800d0cd2062435093a70906105c758869f1876008cac889c92cee18a4336863b03ce03d4178816512da13cc32887d50b85063ea908754831319ac00f8021031e07b40c88eb1015a497c314942f03110646358801f004201142538416831f007c010818f0d6202b427684e50cb9063eac6866b003e0084056862903131f0c5db811882d3001ca7786e682b705a4336866905f21a9405b80bd0d3a1a9c31495eb0e3a056c0c484330cba02f438e82f90cd219b405b808c831302f4b3b801f004247bc314864302ae18ec13286571d5e025c09f80230b4e345c03d8fe3074e013a03dc4ab144a01ec15c89f681eb05a400f802101ea10cc0b5c11d039a02b207ac16907f610f407a815b0c56203c20b827b1d6e0d7a07ac1ed0cda19a400f802105f2189c2e980f5062e49d20b4c3fb003e008400780070ca619544238849002e193c21b89fd02b6067c03396230195056e1fd8047029f07b43e189cb022b289459f40f58c4e211c07a84c1088e203c0f480bc821b048c5b4410387e20f0c1db8b6881e338741e68e9681bf0c2c1b982af2291031e0ff8c64816f1b9405e40ab87460efa04ec7b10f6e071a033c8770141016e033805a811309a47ae405b80b645c2033c27704d244da02dc2712241015629e8537043900fe1fb83aa80770cec17c40338c8213c4277857514c24a14aca85ab018d001e00780df0412025c01d8033008200fc21d80af283e133c05b804900aa0244277925509d259348179035206e3fd401b869b0602001c11d87e528421de43b590390da640f2003c395099e40cc02093d906620b7cb108a7d0afa4a2408584570112237c80688b510ce0d2c0034055801e00fc21d803301be03c4187403f801e00ec06f809700b60c3c019809d064e40bc199903f0f3240ec34887f71f321bf481e82f70e021bfc37580411c8a391c104826b29b2133c0248055021a588408984e7206e2eb4430870e8067037c04b800f006600fc02d8f9904720c3a01fc033001e037cac4830f0dee00cc007803b2b12005ca87801101be0c3c4e79315007e) (ReplayFast.packedGroup 6 0x2ac09d838b074902ae11081131fc5020e04180590df213a4ac3819480bb020c02c805d0df21f7c31f839b27ae065202ec2f900b21be43ef8095014a134c04187150e3a13bc4af863f24c613a49c9805d081657441d581b505ce0d1c0f486bb21de0e4c30e81f880bb1be43ef8f971d5e200494985c880b301641c5867d0c7e1f7c02e80ab004a02bc02c836c815f26f407c80a50146065c09783690226498a055c05d00b20dc41c6901f04da3fe202ec05d01075d0c108405dabba0be40f788570e2a053202cc4150fa21f7c73d802500b205644cb93930c7e0be407e805d1b1657a44b5819d0dce07e43998221024d016617c839306ce058c0ae87328077082c01d4057879a22ba026c3cd14062e945ba8b4d18aa2a6201bc03d0df1000e39395ed2c41000600180bd0e0a3abc04b9255296200dc02680ad015e0b5c8218045046a015c2b489b700021e5425a872903fa315c62c8c5d0c36316a02bc03700063abc8218235015a013405e805901fe03bc02b4059828e3abc04b80af008a410c3ca8215096a1cf4041405780063abc8218097015e0114056804d02161db40629040809b01343bd821500063abc37b869d0e4a1da401b9255012e02f405682d7208608d402b880700b2593c7dc92f901d60e44920806080b3000c75786f70d3a1c9405e9255006e1da43bd8215015a025c16b9043046a015c40387e504123b641ed814700b2083405593cd0d7e5174041d43d01e20f345914059a4aa1bdc099839d065257e202bc7e524fe1d9c1ae8f13073a50f415480eb2c8101360018eaf012e013400889c500063abc92a804d002200dc7598249015a1da405e805f020e0e7415480eb03bd0136757925500061bdc34e87250fca1da43bd8037012e3b6417b82071fa204cc1ce82d70552030c0db9509100e4f340638575240257e411a80c900b100de75792550dee082404b8003017a00dc34e86c10156071c008820d05ce1e7c1c582d7074900de75782930f2a00dc5a28567031900de0018eaf05261e5402b82910e961c14062915b1d2642cc8ba804d1ede1a6c01b8e170d6a4524247830d2a8d013675782910526025c76c80030e961c148ad8e931dae42cc7d791750d36020c35a8f6f04a6123c02686d708aa0b5c7ef40c584e643447a490dd21ca127c7d340ab8e4a071c16b87a080af03ec982400380ae3abc76c83db009e000c10640579d5e3b641ed804f24aa13c427484e109de1c64389871b041a033c01c8eaf04123b6406e83db0746025c06385650926015c0ba80ab018a4512063c737279a25744d7404f8266013a055ced91d5e03741ed83a300723abc04b8175018a031a001ceaf24aa138400e84f1019e13a427787190e261c6c10d8003003a3abc06e83db0746082404b80ab036a083c53e80a681573abc104809701ba133c3a585f30aca094439b895d015608048ad8f6f216645948808a7522e908061398f492192439486c908d08420bfc37640ab841202ac14a839880070374052820100060e8c063420183ee08041e78034818f5904063421b9d5e495406784e909de1c64389871b01ba45e411a829112ba3bc4147940f041e02940fb95e2841f3abc04b80a7018a042a0efd64118c503167578209012e03ac07b80c503ea3a3c30e81df046a0c2c06341df852625748de40cf803a02f40678eaf01ba1c4c38c84e109d213c40ef82092962083ca1380f7047a08d4149895d0f2a1594a5a868703ad083ea5683891d5e02f438981df041213c427484e10e320374067801d2ad215949e6895d1a8e08d41074215ad624592107c1f305da00d41ec8a89164e4b54590420d80225534103d0e700be3f920ffd15b04d244b20f7c62b1e2d06de34f83e083330034ad541918fd618ac41c927f1e2e1a94322415f8a523f1209ec15f00be0eaca6883370dee4a1cb098723016e21dc274813d0756025c02080a72c7e08ec8f8845d05be0a4c4dc837d033104f62f183050e920a64286922d0b5604f432b960e827b04f4820415f8756057c220843d065a0e241c181910dee4a1cb098d39137208cca0f80f7041d06460af843d065a00741c48441017a0eac37b88772c7e1c6469c89b9008213a4a0f849301ee159411e895d0469057e02f814f113a0cda02fcdf10d4a01040db805f0ffe201c0c88a3d0e42057c37b85fd2cc9064602f87ff1be2064404a941e83bf161422041d98bfa257caca4095812e02542fe895f24c5064602f8715100e1ffc40081b7008237c43528eaf0412273c32281d9009216140c882df27b107667578209014613a427781d90af6044c33f41d98bc601040c8802914fa5bf430e837d2616042c4ca96b12ae1064692f92ef2c41017e0db8df10d4a017c3919401246e02342fe895f09de13c437984ff2b2a47140ec8eaf03aa06420ecc1131be20ac4962925f2c420cc49008fcf12a22134b7895d109e906de0db8df101be3aba0dbc04100be1c6c43f415f8af2257c10486f7038d037e6f8880100be17f44af81b701be057a0dbc8010d4a19ec379871315e216243df415f9002017c3bc8df1036e0be42b5833103aa057a0dbc8010d4a1c942788df100be257c2fe81c70f3a56540db81d5804e078c00341b79002017c6f886a50e4a13844af84f10bfa071c3ce860f2b2a47143cd80dd109e39bc99f96f082bf081c843821a81bf)))) (q (q (ReplayFast.packedGroup 6 0x49540014039a22a09dc89340378c62111c01487b3101900a622381e9268d009621880068007000c01280070ea1009600180590c6200940198029254a00dc2149496806f000c3188059004a00cc01492a50fca007401b803912be07044644039804a1c7438a80030c6201640198029254a00dc1f0820b0f4e372c011897f2e621f94274871b085a03f41d8800d12de068c01c805d1bf247bc28985ab09b205544f8890b010e014c594405d82aa00ee2f18a070a7a14ec29485930eaa58140294037866a0eac216805e8067053c0488ab8805301640018025003a18c401480331d623abc2198e6714961ffc0b89594805300a4019c0fd1d5d00a6001802500b20e0ca0c8033005200740b8834280670ff40f1816115d2232a014c0592832000c1c18025005213bc38e801d0c62181430687ff1386110c19e81a7008200ccb109285006e16bca3c81f307fa076a01bc73301d603dc118806280671f4c0bb818710ba3abc2168366805313843188df9056211b442381e70a263ac454f85412c421ffc04e8383067900962ff8002802710cc3a8400380ba1c7401b8059004a020c40087fd012a13a427780a5014602bc0019289096a020403c80130051000e02c803700ba1c7404188010ffa02bc001802509d218c401984a10e0e1ccc985803a815f00742bd80af078900ce42980a3014a13a400e80fd01d6257c40483c5015e031c0ee9743039600cc66683b706f100ce274803300263692063c1b900761524a5e88292c7d000e01280a3014a017427784e109d2020c3fe88010e3a00dc02c801d0c624b1461d800301fa07944af83c5015e06e4b1096350722097a001c0130cb21504057800304be0cec10f81b911c60d3c1c84095812a0174b8580950106009402e803700b219e4373855b11461c7400e80a5014603e407680c707320f1204ac05d01061ff4012803700b200744af80c5012a498c37380c790020294a8187fd015e1ccc2779289018e4964b1080790966097c19d85d910a6087c7078391180a06e2057c01d022602ba063c01d0c3a04b4057c2210675020e7578707004a017438a803700b2007431881030fca2034341817109d2138427780ef014a03e407e926302aa545c24984810106228c4a5819d0bc612cc4ca408382aa12d401dc9951b1100960418037015e01743fe88010e3a1c5402c8631004a214c00e895f03b2498c530803b04be0bbc0ca800d1e82072c0e481fb156a0e149a94083810602be0128eae813b1f843ff899a810701742748082811f06cc20683b0810720e401b863100ba1ff40418d8901d2200402c801d09c213bc75880db013a02bc93191c519ea05d4012880903623d040e480c7079a275c0478a58818f072c0e4911707ba4ca4150409dab2a000c0f091b28107017438e803700b2007404180af0789020e02e809d01061ff44008059003a18c4303959506762a7c1cf800d2b560094153409d8106066404e80af804a257a04ec059003a017427087fd1d6220e401b87150e921b1c40086310c1e4714aca833b03720e7c01282a08107020c02e87fd10021c7438a803700b218c43a28eb1013a486c14680cd12be0764bca803b038e1e840dc409d803a1ff4758883910021c5431885ab0b7e16f42d88213238a565419d81b905c2232a041c05d0ffa016431896dd1bb616c423e8509019a0074758959503721e84465405d8df224bc07e816a806f1c6c01b40598106016402e85e30e365adc37c405d818e020c04e805d015e4b141e9821901e226f440089ca81e3020c962805d072502be063874b015d03be05289b30b621522063c083013a017402c84171d5e1c6c08080ed01fa13840aa85e32a2e0f241e98b650a6e14945af854f16c5020e02c808301de3e1c2f180f1010603bc318880d013a01740638eb108120612078c08301de43ac318880d268e027402e863b046e13a427085132b2a197475885db1fca04148fc40ef810602743f287e1082e1ffc1b290e6818f0f241de8a591a4614f417981548107027402e80590c62031c38d88010ffa020c0ec80ef01d2178a077c3192231036e61d8852818f020c37c40c589d21be2057c05d00b2214a04ec05d0cf9020e012805d80b217fc38d80c5018e036c3ff805d0bc601ec75784e902aa020c1618a290a5214ec6628d751971020e757800b01065d3a02ec5ff01b61ffc06380c500b21c6c2f1871500f60be431884e909c2055402e80ef0aea482c04e91c52b3a2cec36e96f1015d036e31880c7254a1d9c06285ff00b213a406d815509de13a438d807b0c6203bc53092892f4601040cd85ab119a1432077c5e300f6008c2b980ef16862cc459d863700161b7430985250b8e2cbc5838b3903424e32077c07b01722ef206dc631018e4a9465540c7818a01642ff871b0bc601ec20e86311002075400780070122009c3fe85fd012a257ca0f954124c613a4277817514c228ec4d481c91012054c15c808f81b6023a062c0c500970f4c02540c587a618c43f285ff0e3616440cf84e100ba13a40aa92a500b2178c38e871500f60be411b860f238a06d4055809d015e062ca0f40af89de22a42c7894f0b560602055c7c502321e7c7f2405d8c0221ec0e8405980b2006c02e883b010710b43a8405d80b220ec75740598fbe016437c895f00ba020c75788010cfa0294277863f24c6) (q (ReplayFast.packedGroup 6 0x294c02292af106a282c01187c3050e0a4c384800b00e64562005d287210e08fa002c005001600d4219802d0002002c01a8433005a01e2002c00b006a10cc0168079017a13a427084f100261bdc01a8097000a00a40058433001a54e40d9922d0bc6006438e8cf5254a21ac19282368033584c94387490609003600986f7017a025c002800b006a10cc016800d014e05d40f98389070e4abc00c96ef0f8659bcb09928701720ad4119864d163100660098097014e02f401a800503e64abc005819302fe0e1c1c48175001a13a427784f1005210a4219802d20561c7495285e3046e4eac0558ed9042a548402a8c2b2426018c87a4005801600d42148433002608241b5802d0c8618ec03d801f03da079c0b78157012e02b400c941f014e05d431491ef285e0734373802324aa144c3b084e10b4e16ac002804f06761e9c06586a51142022426c81a313d6242c47e82b300fa3da201ac02d006a03543d24035802600a41fa844104f60a0401687a52012406483d80bd099e21c43b084ef1e6a41b453a9064802700b400580131d5d002e016800b082e00ec014803507f226c48f84035807200d401f803b001600b403c8097015a129c015817501c24abc216827b0eaa53ec4a4403f8076002c01681f30f4900d601c803b005200b41fb843d012e05d413d8755022200d201cc03b0052002c3f28038807702b4b3b91ef001600b400c808b00fe3d22005c053008e00a4016803b001625f41d5400b80a600fc02380bd005a00ec00184ef09c213c4ab6800b1d624f9c17881f32cde2394ac880c280a700b401d8750807f00b401d8751008e00a401d802d003a02f400184ef09e200fc19e826f0d4a15d41a29569295a453201fc047005200ec4bf80bd005a13bc278941f0ad60034049803f1a0a060c0bb8187068a25f4020802912fe007405e8003087a01dc117818f129100fe01481f31a720fdc01f940f2de655f2023c0bd005a00ec00184e900f659dc900826f1d62588201dc0bd005a025ca0f803b0c7601ec28983350b4e013a01dc097283e4954a5686f7017a13bc278802d007650041d28595067a03d4505403b812e02f427484af087a0a0413f94bd11ee09ec92a820909de1384278871d02ea0034a5685e3283e00b43aa803b19ea1334594802b218202e4a7d8a1d176a324c63f8891187100ee21e94ad005a16d42ba86071e0206b401d4039a68e02b2018c10702b6017c020811c805f00e414e825b00a500b60239239002a024401681ed2c9a121c928970129b202b40a186ad013218a427985570caa006405d402d8052024400a820500865c04006802d004a01dc425402dac9a5c04211805d090e1ab4b8080ad005e026c33480292b1225fc0068233008651e4034866d0cd64944b268091008e48e400a8205005a10b4079896f2ac201dc15586fb0faa1d2428291290a8605f401880bb0486443202ec4870d5a5c04056802f0136593403480292b1225fc023814303e602540de800f00ba2922017c0292b12011c91c802f060e00fc0f9409b890e1ab4ac480472472198c319830703e501a60149589008e10a4190810e80bb44a404d806900b9026e4df89f2812318440b78091004a00a41028043013617e44b7409b82de0244ac48043004a00a40239239040a026c2ca8307250a04c4ab481f30b5e1b0a04dc091004a003c0b78029002a010c34586690cda026c4e897010cdd026e0148327021d02563518669001a050c11989e48123593401e8338808f5c04003809102f65624048838900e2011a048c091000e026c0238071000e121c35692512c9a005404a409b890e1ab492895892c9a00542138321075600a404ac019015a47bc06e808b01750246b2681348113183c3ff914c810f45643af91b7233a15fc7f64083825609dc3d44081817e469c3ad91ac80e30fd4014400b80165bba031c89f017201d202ecf5f04e23e3a029c05301123daa029c27104ee3d5a01cc03904e209a48a3402983120054014404b85525b2c0d540298052003c02986f9012e00948a78017000e053c02585a100ba2d640318b4117360cd4005941f169e078c1f48b1480c700a400b8053001e053c012914f00ba2d6437c8097000e012c64c806303c6507c5d2833507d62cec0058b2e80c72d64431800b00e10176014800f00a61be44e786ff012e028400b82db1276001c0a7804b2922567419b83351006507c74c860e8053014c02e80e50846273c33586730cf6018c014826b00f305a413b858c80c71684a48806300a6017421189cf0dfe1bf4a518b5917362e9c0058b4f07d64e348a789690802226ca258b1480c7014c02e96490845017602e8015031101760298417012e09f447b917b02820b0c05685a1268e52445d38b5917360fac0058b4e80a7012c029405994a6017c4814053817a014c02c805d24aa1684a488b4117362d64079800b058613a427084f11d62281403181551cda3be411340638a7a149c29c8ba117162ddc3b7854c80bb016492a816c80b3014c0078007004a016402e876b24aa010caa982a680bb02f402e84ef09e2212c44586f30136009441a81792e75017635480b70136024400382170ae2009400782a680b302440a7800f00a602f492a80c503aa202402c966f00ba0cdc10183c1083d0176352805f066a1f0202cc10701be056a029c0bd002a) (ReplayFast.packedGroup 6 0x6a467c400780061c1c00c8003000e4d9c2a54007800600141e68d830fd61c1c6c480072ba2579433387291aee14941698ea11ada226408640078006152c0018005079a1fac2078d83135a2fb46c48cf902a200240038d6c8013000c30c83cd0a6218546dd891d124202cc47a893d2b5e3a8425e84bf0e5204946bb4007800600141e687071132048a002c00316d2002458980050e0e005c5d280231b1200340078b4d079e2e8c0098a990016015c003881f002a1ca4ab99674800f015c00340138fb605ca007c00316d20f9c9a68a99002618ac0074013a58a2e040f585db26ea196400a855314be2e22006c00316d200245898017174a280c00e800316d200245898005002e008c6c48ba507ce280c0e18b890e0e101c1e78ba3079219dc009903322a607c432a870d001a452c5538b80802f000c5b48b13000a1c1c0c8800f879e2e8a004c0030a96000c0d98017079a00245d28b99081a003c1e580b301a62e2452396eb170219043f2808f04fe00945a68dfb02e5009629383e522963af4273400f802e0f345cc977d271e003c5a640098006005c971802527520022012c003079a005c00f8b99081a261c52383cb01660f24b75867711322e0200fc0030a95005e00183cd130e005c5d280198322152a00bc3cd00322d3494e8a99079e005c5d182cd131500660019793079a280c99b914323d202cc5c48ba5004636246d985292b81001600183cd173200145d2840f00324c4ca58962f254623b45a68d890e522e241f181c50a4a4174501919702120adc8a8401980060f340028ba50fd62e644c383c90cee00644f695d12bca199c6c48729171222642928b8105a6573200cc003079219dc1e68005174a2e645a6854b00060f8c1e68987106e22646c48b810c2a249c46d801e800b000c1e68b99102a0014429884f02e60f340128019169900961d692fb1532246c96f91cf172100661e68987080e49c416c800b04c64c5400c881d15320564a2d400580060f341f381bd130e009400284072da605cc3ed854a800b0f345cc800b06e60012012c003079a0f9c0de81f714064174203801d803a2d32011c3cd174a00f414b80dd01b206bc5c080150a5e45942a88b8900462a6494e82bb1625008e1e68ba5035e0a5c06c801501ba2e0429791650aa22e2406b816725e201ac0e7804d16263dbc2e98627010a4cda004cdc30b8200240b94021af26000c4d6401f857a002a00ec7970015006eb2587e50272014200cc37f000b0abc002401787ca0dd40a5834c802b000c42d401380060b2a007c3cd04562a641ba87c8801b3a3c48684f913b20a4c72b400b80060d4a003c06f0bd500161f3859d0849000e0019589001a008c001964d000a0b0c005802907ea001c07f9239090e003c13596e50df6310c231400f801600a41d5956109f50036001964d000a0b0c005802907ea001c07f8019001a121c19086af262a0eac43b84f304d5003600c80170f4e15f400180132c9a0014161800b00520fd400380eb01fe03dc0218049076a005491c8487096a19a42ef800d001e212c025863f24ee117441389b901065c344f2400f801a000c00a800e801b000c00980050586002c01483f5000e03dc00c80150afa593407f800d29661e442f38949024200ba00cd5890005005e001964d0c220014161800b00520fd400380ff0026005c227857d0032003400180430092016c13581d72dca1bec24d83af2d6a003c04080bf0eba021a00cc0150005005e00180150b02002c18d4013a4a2000a007c9a5173d000e00580050586000a005c005003e0082001c07100520034005800f002602f4001863100662324a94809f03464a943d38dcb00460014b1f871d006e4c843f282df0036001c02480f701d6029471082a91c1e19343f480b912162ab2009c029001a002c00787e505be001402493332c42004c21e88d1064a202a009c14f002e0cd2007c007005200340058005001e1be404b80ff002652cc00c814f002e041c98a887705ae13cc97981d68033003c03c4013800e001400780ff0df200a4006800b00f2025c01480050092053c00b931510ee0cd402082d709e64bcc4dc845d1095003e0098029001a002c130800f019e053c00b810700be056a007c0130052003400580cb001e053c00b8336801f004c06586f7017a00a4b1f800d001600741ed84f1009e023419d813d063a003c98585ad285a00642f1401380260012006c00507ee078c003400b80520fd4005801b022a0034014400b8052002c006c00d000e0014024814f002e4c5443b80591206294c09f858b27124a5a006ceaf00f20f6c76c8207009e02f2003c0070881002e0028049086a217c21a800d0015004e0ea8eae801f588c05b400d800a0124550400b84060acc002804900ea328c55b8377071e4502002c0050016211c41d814f000e00a40168017004a54a4ab483ab013e507c0ba8fb7001a00cc3f29541001e016498a880114c2018c08b8c2b22823a6c7b1400d800a001c0058847005200b400b80252a5255a41d5809f0fca550441d814f001e453c08e80ad283e05d4957833514a63edc031400b805a00140a78017001e00c40128007001601ec327865500ce079c19b86a502ca009a005c02d000a053c00b800f00620094003802910960eac3f58aab075e07cc04f80ad283e029c015833503a6))) (q (ReplayFast.packedGroup 6 0x26001800502522da400f80070fca00044d68bed1b064bd403080b32e322b5405493fe800f000c002812926ce36443f2800116d24d0c3d38007286e1eec09140078006001409489ad17da360c5b487070b8e04344ee8e2515aa1c3467c40018006001409480dd1ada0ab43c980070fca18ac9ad880f0002005425183091afe114413581fe800f000c00281290a7d00160018005079a00340088013007a001c52c856922ca210c5264007800600141e6800719f2005c99b80b30011005e00180d7000a0f34008801301ba35b45f680171aee468c52640098006101c00283cd0022004c06e8d6d01ae003445b914315aa35dc00c84bf11f6501c0104007800600141e68011002603746b680d70c460034004833f000e35dc25f801717da103445b8ad5003223ec00d887511ea135c382801d01665d5c010c4fd002a11cc2ec856322550076206803d2a7e503c15488930f1d006e0018005079a004400980dd1ada005c5f6840d116e2b54a44801526b6007a00cc87311e652249ac80e709aa00540598065089e17642b180b1281d005eaa597a6800f000c0098011000a0f340038d91270a468c5f692c92469004e00980ad0006004400283cd002629640038d89001a00246c8870707a632cc00c8d770e56005c956855717da005420688b715aa0514005401980060f346c8924d2dba376c6cd8bed016616fc42681a52b4e1b3c1f78cf8802f000c00283cd0022001c1e98cb3002629646c4863b001a00246c8872b255a3bf45f6853f081a22dc4c5801b0fca2b5409b8fe91afd004e00180071b1200440068009000a0f346c880131ada5a342af8d770e56458407e906a8027000c0028623079a00845f680071b12004400680091b221c2c1e98cb3002e2134315801303d6195456a80191aee12fc71c88f92b5d006600188d3019247d4288860b002a11cc2e8830326c633e2009c003243e00544b08f2b1aed0046001800d000e00440098853002f005c820810120d9005e07e95708027000c0088005079a26b45f681a51b06003400480071b221c1c01e801303ea007467c80231ada005c00c402380060f3405186e30245007600183cd135a2fb46c182251b21006600191610aaa159c6bb83d10029005e001803d002e186431b83cd102e192c48d80191aee3c4c2aa84bd1d8a244200cc63501fe3b1200bc40701fe452a009c003007a069430c83cd206e40f472185610aaa159c6b68d77002a173423a86471ba2246c67c8635080e205c8194011815a000c00283cd135a29645f681a51b06186400680111aee02d40df80e28023000c00283cd135a07dc52c8d830c322fb40068009000e36442619679002a1734489891b123e249c9199243272e21f4a438cf9080e00442a38d8910a641ec82e8817092e002a008c003206e00f4429906c801b000c0048005079a14540068d83001e35b40088a590a4e14e40098d768023000c00283cd001200346c1800f1ada26b45f6968d1aee14946c4803d00222b540fa971909ee40f2008c003000e003400283cd0012360c0078d6d2d1a35dc28f8015014626b45f68d910e0e51ec6bf85c7021a38943718cf8801f000c28a85190a6614ac00b400d800614540048005079a003c0088d6d001a00646c4935b10860054b9f85171f7224546bb40198006145428d85350a5a005e6bb8a5922fa0052008c003001e00240038005079a1c1c06e8d89002e00840088bec802f000c6c4851514b201b429d8013898651cc00a401180060f346c8968d1aee0f4c3958521196606a40088014801f000c5268004801b000c2678515001200141e6979314b25cfc28e91f31aed00260018005079a003438380090e621cdc29f83d30c56210c6598683078d00260018013000a0f340078bed034a00246b68623001a1ca40038d911b123a841e981a9127232cc67c888f07b2179c0dd8d8f070a046c56a964b2ebe35fa009c003000a0f340078bed001235b40068729000e36440098d890a3614d429683d3035235dc52c8015196633e472484070991004e00183cd0e7a35dc28b801526b6152a007c009001a5e4c05640098006003400283cd000e03741e98cb3001e00245f681b3081a22dc92687ef15aa1d2435d86c7149a1f9400d898b011e275c140811f14f20c8c068908700150026001800d000a0f3400380dd07a632cc6c487291b221c1c0d48cf9080e0b642f3838515aa14fc0a4952900121b3c6bb816302be1fd452c400f8006001c00680dd000a3624007884d079a0f4c65987291b221c1c0048d7700da1484010801517da06a4008ccf9080e4d7406087f48013000c3f28729079a49343a0874517da1694004400f8006145431483cd23de195c00a85ab0a76148452c93c71aed00360018729000a0f340038d83001a35dc39e8d8910a6003c6b680110a7a14dc52c927d0029004600183cd001e35b430c864b124224f41ec8012801f14c475089990c2900360018005079a26b45f68d830e52001c6c88707288e29640078d6d07a2146400a8017007a159c81b853f07a607d400887db0019005e00185191b125294750400f800600141e68d830e52001c6c8800f1b12214ca5285251322004e3b18d8f0e0a1f949a3400f800600141e68007135a2fb43948d910e0e1cc439b81a919f214fc1e98631103a0042006ccf900060f340d48d908013) (q (ReplayFast.packedGroup 2 0x432004c0031b222da438382251c4a06a428a85c70b9a1ca4a1b8015001e088c6b6400780060014094801f26ce364400089ad17da360c5b480071ada002467c822503521ca40074009800600140948b69003e00044d68bed1b061c1c20380091afe171c08691fd05b213e408f931504c62b5440e822d13b1) (ReplayFast.packedGroup 1 0x30206000c00280011b120acc00540018006001409480011b0626b45f6801f26ce002467c80072832)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36842 : (runProg 6 (evenMask 217) (s36842,get4 s36842 0) p36842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h64 h70 h78 h84 h87 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3195,(R Z7302 u16 16),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4764 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1606 87),(R (R Z5295 u60 60) u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2321 109),Z6005,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z185,Z3417,Z7401,Z185⟩,⟨(R u87 Z1178 87),Z4897,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z1830 107),(R Z5399 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2518 113),(R Z6346 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3688,(R Z7511 u64 64),(R u70 Z395 70)⟩,⟨(R u30 Z1312 30),(R (R Z5055 u60 60) u124 124),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2021,(R (R Z5684 u60 60) u124 124),Z2021,Z2021⟩,⟨(R u113 Z2726 113),(R Z6670 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z599,(R Z4138 u78 78),(R Z7732 u64 64),Z599⟩,⟨Z1434,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1434,Z1434⟩,⟨Z2176,Z5779,Z2176,Z2176⟩,⟨Z2881,Z6869,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3237,(R Z7324 u16 16),(R u65 Z29 65)⟩,⟨(R Z957 u23 23),(R (R (R Z4796 u60 60) u84 84) u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u30 Z1627 30),(R Z5343 u84 84),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2337 45),Z6156,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3489,Z7423,(R u65 Z239 65)⟩,⟨(R u87 Z1195 87),(R (R Z4934 u60 60) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1873,Z5591,Z1873,Z1873⟩,⟨(R u113 Z2551 113),Z6420,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z475,Z3761,Z7576,Z475⟩,⟨Z1335,(R (R Z5079 u78 78) u84 84),Z1335,Z1335⟩,⟨Z2055,Z5710,Z2055,Z2055⟩,⟨(R Z2783 u86 86),Z6758,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z617,(R Z4278 u84 84),(R Z7829 u64 64),Z617⟩,⟨Z1505,(R Z5188 u78 78),Z1505,Z1505⟩,⟨(R u43 Z2223 43),Z5800,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2934 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3300,(R (R Z7342 u16 16) u64 64),(R u70 (R u65 Z66 65) 70)⟩,⟨Z996,Z4849,Z996,Z996⟩,⟨(R Z1675 u94 94),(R Z5362 u84 84),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u87 Z332 87),Z3553,Z7451,(R u87 Z332 87)⟩,⟨(R Z1226 u23 23),(R (R Z4999 u60 60) u124 124),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u45 Z1905 45),(R (R Z5629 u60 60) u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2605 113),Z6466,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z509,Z3831,Z7644,Z509⟩,⟨Z1361,(R Z5125 u78 78),Z1361,Z1361⟩,⟨Z2072,Z5736,Z2072,Z2072⟩,⟨(R u87 Z2829 87),Z6787,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z747 u16 16),Z4507,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1526 30),Z5241,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u107 Z2240 107),(R (R Z5836 u60 60) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2994 u124 124),(R Z7182 u16 16),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3322,(R Z7379 u16 16),(R u65 Z130 65)⟩,⟨(R u87 Z1082 87),Z4870,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1772,(R Z5378 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2490 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3633,Z7484,(R (R Z375 u6 6) u16 16)⟩,⟨Z1287,(R (R Z5026 u60 60) u124 124),Z1287,Z1287⟩,⟨(R u70 Z1979 70),(R (R Z5651 u60 60) u124 124),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6548,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u107 Z557 107),Z3881,Z7675,(R u107 Z557 107)⟩,⟨Z1408,(R Z5149 u78 78),Z1408,Z1408⟩,⟨Z2091,Z5757,Z2091,Z2091⟩,⟨(R Z2862 u64 64),Z6819,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z810,(R (R Z4724 u60 60) u124 124),Z810,Z810⟩,⟨Z1576,(R (R Z5265 u60 60) u124 124),Z1576,Z1576⟩,⟨(R u45 Z2299 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3137 109),Z7238,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3205,(R (R Z7306 u16 16) u64 64),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4773,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,Z5303,Z1610,Z1610⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3434,Z7407,(R Z191 u84 84)⟩,⟨(R u87 Z1182 87),(R (R Z4905 u78 78) u84 84),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1849,(R Z5406 u84 84),Z1849,Z1849⟩,⟨Z2522,Z6356,Z2522,Z2522⟩⟩,⟨⟨Z399,Z3708,Z7552,Z399⟩,⟨Z1316,(R Z5061 u78 78),Z1316,Z1316⟩,⟨Z2035,Z5691,Z2035,Z2035⟩,⟨(R u22 Z2749 22),Z6694,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z605,(R (R (R Z4180 u60 60) u78 78) u124 124),Z7754,Z605⟩,⟨Z1451,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1451,Z1451⟩,⟨Z2200,(R (R Z5783 u60 60) u124 124),Z2200,Z2200⟩,⟨Z2885,(R Z6873 u64 64),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3246,(R Z7328 u16 16),(R u65 Z34 65)⟩,⟨(R Z962 u23 23),Z4833,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1657,(R Z5348 u84 84),Z1657,Z1657⟩,⟨(R u109 Z2357 109),Z6176,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3498,Z7428,(R (R u70 Z295 70) u78 78)⟩,⟨(R u87 Z1199 87),(R Z4943 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1879,Z5598,Z1879,Z1879⟩,⟨(R u113 Z2555 113),Z6430,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z483,Z3769,(R Z7596 u64 64),Z483⟩,⟨Z1342,(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),Z1342,Z1342⟩,⟨Z2059,Z5715,Z2059,Z2059⟩,⟨Z2787,(R Z6767 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4304 u60 60) u84 84) u124 124),(R Z7836 u64 64),(R u45 Z627 45)⟩,⟨Z1510,(R Z5195 u84 84),Z1510,Z1510⟩,⟨(R u107 Z2227 107),Z5809,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2965,Z7111,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3310,(R Z7351 u16 16),(R u65 Z70 65)⟩,⟨Z1000,Z4855,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5366 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6256 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u87 Z336 87),Z3572,(R Z7467 u64 64),(R u87 Z336 87)⟩,⟨Z1247,Z5010,Z1247,Z1247⟩,⟨(R u109 Z1930 109),Z5636,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2616 113),Z6472,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3845,(R Z7651 u64 64),(R u43 Z519 43)⟩,⟨Z1369,(R Z5130 u78 78),Z1369,Z1369⟩,⟨Z2079,Z5743,Z2079,Z2079⟩,⟨Z2834,(R Z6792 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z752,(R (R Z4544 u60 60) u124 124),Z752,Z752⟩,⟨(R u30 (R u22 Z1530 22) 30),Z5247,(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u43 Z2244 43),Z5845,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),Z7189,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z158,Z3341,(R Z7384 u16 16),Z158⟩,⟨(R u30 (R u22 Z1097 22) 30),Z4874,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z1778,(R Z5382 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2506 113),Z6302,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3641,Z7489,(R u70 Z380 70)⟩,⟨Z1296,Z5034,Z1296,Z1296⟩,⟨(R u70 Z1985 70),Z5658,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6560,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z579,Z3885,Z7679,Z579⟩,⟨Z1412,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1412,Z1412⟩,⟨Z2095,Z5763,Z2095,Z2095⟩,⟨Z2867,Z6824,Z2867,Z2867⟩⟩,⟨⟨Z820,Z4741,Z820,Z820⟩,⟨Z1584,Z5271,Z1584,Z1584⟩,⟨(R u45 Z2308 45),Z5871,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3145 109),Z7280,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3209 u94 94),(R Z7314 u16 16),(R u65 Z21 65)⟩,⟨Z907,(R Z4788 u84 84),Z907,Z907⟩,⟨Z1614,(R (R Z5307 u60 60) u124 124),Z1614,Z1614⟩,⟨Z2329,Z6112,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z206 1),Z3454,Z7412,(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),(R Z4912 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1856,(R Z5410 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2527 49),Z6392,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3721,(R Z7566 u64 64),(R u65 Z434 65)⟩,⟨(R u30 Z1320 30),(R Z5068 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2047,Z5698,Z2047,Z2047⟩,⟨Z2762,(R Z6706 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z609,Z4216,(R Z7762 u64 64),Z609⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z5180 u60 60) u78 78) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2204,(R (R Z5787 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2889,(R Z6883 u64 64),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3261,(R Z7333 u16 16),(R u1 Z39 1)⟩,⟨Z982,Z4837,Z982,Z982⟩,⟨Z1661,(R Z5352 u84 84),Z1661,Z1661⟩,⟨(R u109 Z2363 109),Z6218,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),Z3506,Z7432,(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨(R u22 Z1213 22),(R Z4950 u84 84),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z1884,Z5612,Z1884,Z1884⟩,⟨Z2574,Z6438,Z2574,Z2574⟩⟩,⟨⟨Z495,Z3800,(R Z7622 u64 64),Z495⟩,⟨Z1349,(R Z5116 u78 78),Z1349,Z1349⟩,⟨Z2063,Z5721,Z2063,Z2063⟩,⟨(R u87 Z2817 87),(R Z6775 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4460 u60 60) u124 124),(R Z7841 u64 64),(R u109 Z659 109)⟩,⟨(R Z1516 u94 94),(R Z5200 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2232 107),(R (R Z5820 u60 60) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2978,(R Z7136 u64 64),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3314,(R Z7358 u16 16),(R u1 Z100 1)⟩,⟨Z1004,Z4859,Z1004,Z1004⟩,⟨Z1742,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1742,Z1742⟩,⟨Z2479,(R Z6272 u16 16),Z2479,Z2479⟩⟩,⟨⟨(R u87 Z345 87),Z3609,(R Z7473 u64 64),(R u87 Z345 87)⟩,⟨Z1275,Z5014,Z1275,Z1275⟩,⟨Z1955,(R (R Z5640 u60 60) u124 124),Z1955,Z1955⟩,⟨Z2647,Z6484,Z2647,Z2647⟩⟩,⟨⟨(R u43 Z531 43),Z3861,Z7664,(R u43 Z531 43)⟩,⟨Z1388,(R Z5137 u78 78),Z1388,Z1388⟩,⟨Z2083,(R (R Z5747 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2844,Z6801,Z2844,Z2844⟩⟩,⟨⟨Z764,(R (R Z4612 u60 60) u124 124),Z764,Z764⟩,⟨(R u30 Z1535 30),Z5254,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u43 Z2251 43),(R (R Z5854 u60 60) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3044 107),Z7200,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z163,Z3388,(R Z7389 u16 16),Z163⟩,⟨(R u30 (R u22 Z1104 22) 30),Z4881,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1782,(R Z5386 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z6324,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z384,Z3656,(R Z7500 u64 64),Z384⟩,⟨Z1304,Z5043,Z1304,Z1304⟩,⟨(R u70 Z1989 70),Z5662,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2708 113),Z6616,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z589,Z4000,Z7683,Z589⟩,⟨Z1416,(R Z5160 u78 78),Z1416,Z1416⟩,⟨Z2101,Z5768,Z2101,Z2101⟩,⟨Z2871,Z6833,Z2871,Z2871⟩⟩,⟨⟨(R Z824 u78 78),Z4747,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1594 u23 23),Z5276,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2312 45),Z5972,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3153,(R Z7293 u16 16),Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3232 u64 64),(R (R Z7319 u16 16) u64 64),(R u65 Z25 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4792 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u87 Z1618 87),Z5312,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2333 45),Z6124,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3464,Z7418,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1190 87),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1863,(R Z5414 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z6406,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z455,Z3756,Z7572,Z455⟩,⟨(R u30 Z1324 30),(R (R Z5075 u78 78) u84 84),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2051,(R (R Z5702 u60 60) u124 124),Z2051,Z2051⟩,⟨Z2772,(R Z6732 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z613,(R Z4266 u84 84),(R Z7814 u64 64),Z613⟩,⟨(R u30 Z1468 30),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2213 43),(R (R Z5793 u60 60) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R Z7058 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3293,(R Z7338 u16 16),(R u70 (R u65 Z62 65) 70)⟩,⟨Z992,Z4845,Z992,Z992⟩,⟨Z1671,(R Z5358 u84 84),Z1671,Z1671⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z326 u23 23),Z3522,Z7442,(R Z326 u23 23)⟩,⟨(R u22 Z1217 22),(R (R Z4988 u60 60) u124 124),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z1888,Z5620,Z1888,Z1888⟩,⟨(R u49 Z2588 49),(R Z6448 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z505,Z3827,(R Z7629 u64 64),Z505⟩,⟨(R Z1356 u94 94),(R Z5120 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2067,(R (R Z5729 u60 60) u124 124),Z2067,Z2067⟩,⟨Z2821,Z6780,Z2821,Z2821⟩⟩,⟨⟨(R Z665 u78 78),Z4492,(R Z7845 u64 64),(R Z665 u78 78)⟩,⟨(R u30 Z1522 30),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2236 107),(R (R Z5829 u60 60) u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2990,(R Z7175 u16 16),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3318,(R Z7371 u16 16),(R u65 Z118 65)⟩,⟨Z1008,(R (R Z4865 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1768,(R Z5374 u84 84),Z1768,Z1768⟩,⟨Z2483,(R Z6282 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z359,Z3618,(R Z7478 u64 64),Z359⟩,⟨Z1281,Z5022,Z1281,Z1281⟩,⟨(R Z1969 u6 6),Z5646,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2652 u60 60),(R Z6492 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u107 Z548 107),Z3874,Z7669,(R u107 Z548 107)⟩,⟨Z1394,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1394,Z1394⟩,⟨Z2087,(R (R Z5751 u60 60) u124 124),Z2087,Z2087⟩,⟨Z2852,Z6812,Z2852,Z2852⟩⟩,⟨⟨Z775,(R (R Z4684 u60 60) u124 124),Z775,Z775⟩,⟨(R u30 (R u22 Z1539 22) 30),Z5258,(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨(R u107 Z2273 107),(R (R Z5860 u60 60) u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3108 45),Z7232,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z174,Z3395,(R (R Z7394 u16 16) u64 64),Z174⟩,⟨(R u30 (R u22 Z1113 22) 30),(R (R Z4891 u60 60) u124 124),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨(R u107 Z1818 107),(R Z5393 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),Z6334,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3677,Z7506,(R u70 Z391 70)⟩,⟨(R u30 Z1308 30),(R (R Z5051 u60 60) u124 124),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2012,(R (R Z5669 u60 60) u124 124),Z2012,Z2012⟩,⟨(R u113 Z2718 113),Z6648,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z593,Z4046,Z7693,Z593⟩,⟨Z1424,(R Z5164 u78 78),Z1424,Z1424⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5772,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2877,(R Z6847 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z828,(R Z4758 u78 78),Z828,Z828⟩,⟨Z1602,Z5288,Z1602,Z1602⟩,⟨(R u109 Z2316 109),Z5984,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3179 u64 64),(R Z7297 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3196,(R Z7303 u16 16),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1607 87),Z5297,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2322 109),Z6006,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3418,Z7404,(R Z188 u84 84)⟩,⟨(R u87 Z1179 87),(R (R Z4898 u60 60) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1833,(R Z5402 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2519 113),(R Z6348 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z396,Z3691,Z7526,Z396⟩,⟨(R u30 Z1313 30),Z5056,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2022,Z5685,Z2022,Z2022⟩,⟨Z2731,(R Z6672 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z602,(R Z4144 u78 78),Z7744,Z602⟩,⟨Z1440,(R Z5170 u78 78),Z1440,Z1440⟩,⟨Z2177,(R (R Z5780 u60 60) u124 124),Z2177,Z2177⟩,⟨Z2882,Z6870,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3239,(R Z7325 u16 16),(R u65 Z30 65)⟩,⟨(R Z958 u23 23),(R Z4797 u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u30 Z1636 30),(R Z5344 u84 84),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2338 45),Z6160,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u70 Z277 70),Z3493,Z7424,(R u70 Z277 70)⟩,⟨(R u87 Z1196 87),(R Z4939 u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1875,Z5593,Z1875,Z1875⟩,⟨(R u113 Z2552 113),Z6422,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z477,Z3762,(R Z7577 u64 64),Z477⟩,⟨Z1336,(R (R Z5080 u78 78) u84 84),Z1336,Z1336⟩,⟨Z2056,Z5712,Z2056,Z2056⟩,⟨(R Z2784 u86 86),(R Z6763 u64 64),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z618,(R Z4294 u84 84),Z7833,Z618⟩,⟨Z1506,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1506,Z1506⟩,⟨(R u43 Z2224 43),(R (R Z5804 u60 60) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),Z7070,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3304,(R Z7343 u16 16),(R u70 (R u65 Z67 65) 70)⟩,⟨Z997,Z4850,Z997,Z997⟩,⟨Z1676,(R Z5363 u84 84),Z1676,Z1676⟩,⟨Z2435,(R Z6245 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z333,Z3555,(R Z7452 u64 64),Z333⟩,⟨(R u87 Z1235 87),Z5002,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 Z1918 109),Z5630,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),Z6468,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3832,Z7646,(R Z510 u78 78)⟩,⟨Z1362,(R Z5126 u78 78),Z1362,Z1362⟩,⟨Z2076,Z5737,Z2076,Z2076⟩,⟨(R u87 Z2831 87),Z6788,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z748 u16 16),Z4508,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 (R u22 Z1527 22) 30),Z5242,(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u107 Z2241 107),(R (R Z5840 u60 60) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2995 u124 124),(R Z7184 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3324,(R Z7380 u16 16),Z139⟩,⟨(R u87 Z1083 87),Z4871,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1774,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1774,Z1774⟩,⟨(R u49 Z2495 49),Z6296,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3635,(R Z7485 u64 64),(R (R Z377 u6 6) u16 16)⟩,⟨Z1290,Z5027,Z1290,Z1290⟩,⟨Z1981,Z5652,Z1981,Z1981⟩,⟨(R Z2677 u84 84),Z6552,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u107 Z558 107),Z3882,Z7676,(R u107 Z558 107)⟩,⟨Z1409,(R Z5150 u78 78),Z1409,Z1409⟩,⟨Z2092,(R (R Z5758 u60 60) u124 124),Z2092,Z2092⟩,⟨(R Z2864 u64 64),Z6821,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4728 u60 60) u124 124),Z811,Z811⟩,⟨Z1578,Z5267,Z1578,Z1578⟩,⟨(R u45 Z2300 45),Z5868,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3139 109),Z7246,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3206 u94 94),(R Z7307 u16 16),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4781 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,(R (R Z5304 u60 60) u124 124),Z1611,Z1611⟩,⟨(R u109 Z2326 109),Z6014,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3439,Z7408,(R Z192 u84 84)⟩,⟨(R u87 Z1183 87),(R Z4908 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1850,(R Z5407 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z6364,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z404,Z3710,Z7557,Z404⟩,⟨Z1317,(R Z5064 u78 78),Z1317,Z1317⟩,⟨Z2043,Z5692,Z2043,Z2043⟩,⟨(R u22 Z2750 22),Z6696,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z606,(R Z4182 u78 78),Z7755,Z606⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5176 u78 78),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2201,Z5784,Z2201,Z2201⟩,⟨Z2886,Z6874,Z2886,Z2886⟩⟩⟩,⟨⟨⟨Z35,Z3248,(R Z7330 u16 16),Z35⟩,⟨(R u87 Z979 87),Z4834,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1658,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1658,Z1658⟩,⟨(R u109 Z2358 109),Z6182,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3500,Z7429,(R (R u70 Z296 70) u86 86)⟩,⟨(R u87 Z1200 87),(R Z4946 u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1880,Z5600,Z1880,Z1880⟩,⟨(R u113 Z2556 113),Z6432,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z484,Z3793,Z7607,Z484⟩,⟨Z1343,(R (R Z5086 u78 78) u84 84),Z1343,Z1343⟩,⟨Z2060,Z5716,Z2060,Z2060⟩,⟨Z2795,(R Z6769 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u45 Z628 45),Z4426,Z7837,(R u45 Z628 45)⟩,⟨(R Z1513 u94 94),(R Z5197 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z5814 u60 60) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2968 u60 60),Z7114,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3311 u124 124),(R Z7354 u16 16),(R u65 Z71 65)⟩,⟨Z1001,(R (R Z4856 u60 60) u124 124),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5367 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6264 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u87 Z340 87),Z3575,Z7468,(R u87 Z340 87)⟩,⟨(R (R Z1253 u84 84) u86 86),Z5011,(R (R Z1253 u84 84) u86 86),(R (R Z1253 u84 84) u86 86)⟩,⟨(R u109 Z1931 109),Z5637,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),Z6476,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3847,Z7661,(R u43 Z522 43)⟩,⟨Z1371,(R Z5132 u78 78),Z1371,Z1371⟩,⟨Z2080,(R (R Z5744 u60 60) u124 124),Z2080,Z2080⟩,⟨Z2840,Z6794,Z2840,Z2840⟩⟩,⟨⟨Z753,(R (R Z4578 u60 60) u124 124),Z753,Z753⟩,⟨(R u30 Z1531 30),Z5248,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u43 Z2246 43),Z5846,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3037 107),Z7190,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z159,Z3357,(R Z7385 u16 16),Z159⟩,⟨(R u22 Z1099 22),Z4876,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1779,(R Z5383 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2507 113),Z6304,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 Z381 70),Z3652,Z7493,(R u70 Z381 70)⟩,⟨Z1299,Z5036,Z1299,Z1299⟩,⟨Z1986,Z5659,Z1986,Z1986⟩,⟨Z2681,(R Z6568 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z586 u16 16),Z3886,Z7680,(R Z586 u16 16)⟩,⟨Z1413,(R Z5155 u78 78),Z1413,Z1413⟩,⟨Z2096,Z5764,Z2096,Z2096⟩,⟨Z2868,Z6825,Z2868,Z2868⟩⟩,⟨⟨Z821,Z4742,Z821,Z821⟩,⟨Z1585,Z5273,Z1585,Z1585⟩,⟨(R u45 Z2309 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3147 109),(R Z7282 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3210 u94 94),(R Z7315 u16 16),(R u65 Z22 65)⟩,⟨Z929,(R Z4789 u84 84),Z929,Z929⟩,⟨(R u87 Z1615 87),Z5308,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2330 45),Z6116,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3460,Z7413,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1187 87),(R Z4913 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1858,(R Z5411 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2528 49),(R Z6400 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3733,Z7567,(R u65 Z437 65)⟩,⟨Z1321,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1321,Z1321⟩,⟨Z2048,(R (R Z5699 u60 60) u124 124),Z2048,Z2048⟩,⟨Z2763,(R Z6708 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z610,(R (R Z4241 u60 60) u124 124),(R Z7765 u64 64),Z610⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5181 u78 78),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2205,Z5789,Z2205,Z2205⟩,⟨Z2890,Z7041,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3262,(R Z7335 u16 16),(R u1 Z43 1)⟩,⟨(R Z986 u84 84),Z4838,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1668,(R Z5353 u84 84),Z1668,Z1668⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6230 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z300,Z3517,(R Z7433 u64 64),Z300⟩,⟨(R u22 Z1214 22),Z4979,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1885,(R (R Z5614 u60 60) u124 124),Z1885,Z1885⟩,⟨Z2575,Z6440,Z2575,Z2575⟩⟩,⟨⟨Z499,Z3813,Z7623,Z499⟩,⟨Z1353,(R Z5117 u78 78),Z1353,Z1353⟩,⟨Z2064,(R (R Z5722 u60 60) u124 124),Z2064,Z2064⟩,⟨Z2818,(R Z6776 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u109 Z660 109),Z4470,(R Z7842 u64 64),(R u109 Z660 109)⟩,⟨(R Z1517 u94 94),(R Z5201 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2233 107),Z5821,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2979,(R Z7162 u64 64),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3315 u124 124),(R Z7359 u16 16),(R u65 Z115 65)⟩,⟨Z1005,Z4861,Z1005,Z1005⟩,⟨Z1754,(R Z5371 u84 84),Z1754,Z1754⟩,⟨Z2480,(R Z6276 u16 16),Z2480,Z2480⟩⟩,⟨⟨(R u87 Z346 87),Z3613,Z7474,(R u87 Z346 87)⟩,⟨Z1276,Z5017,Z1276,Z1276⟩,⟨Z1964,Z5641,Z1964,Z1964⟩,⟨(R Z2649 u60 60),Z6486,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u107 Z542 107),Z3866,(R Z7666 u64 64),(R u107 Z542 107)⟩,⟨Z1389,(R Z5138 u78 78),Z1389,Z1389⟩,⟨Z2084,Z5748,Z2084,Z2084⟩,⟨Z2846,Z6802,Z2846,Z2846⟩⟩,⟨⟨Z772,(R (R Z4664 u60 60) u124 124),Z772,Z772⟩,⟨(R u30 (R u22 Z1536 22) 30),(R (R Z5255 u60 60) u124 124),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u107 Z2269 107),Z5855,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3045 107),(R Z7201 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z164,Z3392,(R (R Z7391 u16 16) u64 64),Z164⟩,⟨(R u30 (R u22 Z1106 22) 30),Z4884,(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1784,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2511 113),Z6326,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z386,Z3671,Z7502,Z386⟩,⟨Z1305,(R (R Z5044 u60 60) u124 124),Z1305,Z1305⟩,⟨Z1990,Z5665,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z6620,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4006,(R Z7684 u64 64),(R Z590 u16 16)⟩,⟨Z1418,(R Z5161 u78 78),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5769,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2873,Z6842,Z2873,Z2873⟩⟩,⟨⟨(R Z825 u78 78),(R (R Z4748 u60 60) u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1599,Z5281,Z1599,Z1599⟩,⟨(R u109 Z2313 109),Z5976,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R Z7294 u16 16),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3234 u64 64),(R Z7320 u16 16),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),(R Z4793 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1621,(R Z5340 u84 84),Z1621,Z1621⟩,⟨(R u45 Z2334 45),Z6132,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3465,Z7419,(R u65 Z231 65)⟩,⟨(R u87 Z1191 87),(R Z4919 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1866,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1866,Z1866⟩,⟨(R u49 Z2532 49),Z6410,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z459,Z3758,Z7573,Z459⟩,⟨(R u30 Z1325 30),(R (R Z5076 u78 78) u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2052,(R (R Z5705 u60 60) u124 124),Z2052,Z2052⟩,⟨Z2774,Z6733,Z2774,Z2774⟩⟩,⟨⟨Z614,(R Z4270 u84 84),(R Z7822 u64 64),Z614⟩,⟨(R u30 Z1471 30),(R Z5185 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2214 43),Z5797,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),(R Z7062 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3294,(R Z7339 u16 16),(R u65 Z63 65)⟩,⟨Z993,(R (R Z4846 u60 60) u124 124),Z993,Z993⟩,⟨(R Z1672 u94 94),(R Z5359 u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6238 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z328,Z3524,(R Z7443 u64 64),Z328⟩,⟨Z1218,Z4989,Z1218,Z1218⟩,⟨Z1889,(R (R Z5622 u60 60) u124 124),Z1889,Z1889⟩,⟨(R u113 Z2602 113),Z6456,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3828,(R Z7632 u64 64),(R Z506 u78 78)⟩,⟨(R Z1358 u94 94),(R Z5122 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2068,Z5730,Z2068,Z2068⟩,⟨(R u87 Z2822 87),Z6781,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R (R Z4502 u60 60) u124 124),(R Z7847 u64 64),(R (R Z693 u6 6) u16 16)⟩,⟨(R u30 Z1523 30),(R Z5206 u84 84),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2237 107),Z5830,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2991,(R Z7176 u16 16),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,(R Z7373 u16 16),(R u65 Z126 65)⟩,⟨Z1009,Z4867,Z1009,Z1009⟩,⟨Z1769,(R Z5375 u84 84),Z1769,Z1769⟩,⟨Z2484,(R Z6284 u16 16),Z2484,Z2484⟩⟩,⟨⟨Z360,Z3619,Z7479,Z360⟩,⟨Z1283,Z5023,Z1283,Z1283⟩,⟨(R u70 Z1973 70),(R (R Z5647 u60 60) u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2660,Z6518,Z2660,Z2660⟩⟩,⟨⟨(R u107 Z551 107),Z3875,(R Z7672 u64 64),(R u107 Z551 107)⟩,⟨Z1395,(R Z5146 u78 78),Z1395,Z1395⟩,⟨Z2088,Z5754,Z2088,Z2088⟩,⟨Z2853,Z6813,Z2853,Z2853⟩⟩,⟨⟨Z776,(R (R Z4700 u60 60) u124 124),Z776,Z776⟩,⟨Z1572,Z5261,Z1572,Z1572⟩,⟨(R u107 Z2275 107),(R (R Z5861 u60 60) u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3115 45),Z7233,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z176,Z3397,(R (R Z7396 u16 16) u64 64),Z176⟩,⟨(R u87 Z1175 87),Z4894,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z1819 107),(R (R (R Z5394 u60 60) u84 84) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z6336,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3680,Z7507,(R u70 Z392 70)⟩,⟨Z1309,Z5052,Z1309,Z1309⟩,⟨Z2017,Z5671,Z2017,Z2017⟩,⟨(R u113 Z2719 113),(R Z6650 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z594,Z4076,Z7695,Z594⟩,⟨Z1425,(R Z5165 u78 78),Z1425,Z1425⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5773,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,Z6857,Z2878,Z2878⟩⟩,⟨⟨(R Z829 u78 78),(R Z4759 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u87 Z1603 87),(R (R Z5289 u60 60) u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2317 109),Z5992,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3185,(R Z7299 u16 16),Z3185,Z3185⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3198,(R Z7304 u16 16),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4766 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1608,Z5298,Z1608,Z1608⟩,⟨(R u109 Z2323 109),Z6007,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z189,Z3432,Z7405,Z189⟩,⟨(R u87 Z1180 87),(R (R Z4901 u60 60) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1837,(R Z5404 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2520 113),Z6350,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z397,Z3694,Z7527,Z397⟩,⟨(R u30 Z1314 30),(R (R Z5057 u78 78) u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2028,Z5688,Z2028,Z2028⟩,⟨Z2734,Z6674,Z2734,Z2734⟩⟩,⟨⟨Z603,(R Z4146 u78 78),(R Z7747 u64 64),Z603⟩,⟨Z1442,(R Z5171 u78 78),Z1442,Z1442⟩,⟨Z2178,Z5781,Z2178,Z2178⟩,⟨Z2883,Z6871,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3241,(R Z7326 u16 16),(R u65 Z31 65)⟩,⟨(R Z959 u23 23),Z4827,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5346 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2339 45),(R Z6168 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u70 Z286 70),Z3495,Z7426,(R u70 Z286 70)⟩,⟨(R u87 Z1197 87),(R Z4941 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1876,(R (R Z5595 u60 60) u124 124),Z1876,Z1876⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z478,Z3763,Z7584,Z478⟩,⟨Z1337,(R (R Z5081 u78 78) u84 84),Z1337,Z1337⟩,⟨Z2057,Z5713,Z2057,Z2057⟩,⟨(R Z2785 u86 86),(R Z6764 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4301 u60 60) u84 84) u124 124),Z7834,(R u45 Z622 45)⟩,⟨Z1507,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1507,Z1507⟩,⟨(R u43 Z2225 43),Z5807,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,Z7078,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3305,(R Z7345 u16 16),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,Z4852,Z998,Z998⟩,⟨(R Z1677 u94 94),(R Z5364 u84 84),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R Z2456 u64 64),(R Z6246 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u87 Z334 87),Z3557,Z7463,(R u87 Z334 87)⟩,⟨(R u87 Z1236 87),Z5003,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 Z1924 109),Z5633,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),Z6469,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3842,Z7647,(R Z511 u78 78)⟩,⟨Z1365,(R Z5127 u78 78),Z1365,Z1365⟩,⟨Z2077,(R (R Z5740 u60 60) u124 124),Z2077,Z2077⟩,⟨(R u87 Z2832 87),Z6789,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z749 u16 16),Z4516,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 (R u22 Z1528 22) 30),(R (R Z5244 u60 60) u124 124),(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨Z2242,Z5843,Z2242,Z2242⟩,⟨(R Z2996 u124 124),(R Z7186 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3326,(R (R Z7382 u16 16) u64 64),Z141⟩,⟨(R Z1093 u86 86),Z4872,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1775,(R Z5380 u84 84),Z1775,Z1775⟩,⟨(R u49 Z2496 49),Z6298,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3637,(R Z7487 u64 64),(R Z378 u16 16)⟩,⟨Z1292,Z5032,Z1292,Z1292⟩,⟨(R u70 Z1982 70),Z5653,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6554,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z559,Z3883,(R Z7677 u64 64),Z559⟩,⟨Z1410,(R Z5152 u78 78),Z1410,Z1410⟩,⟨Z2093,Z5759,Z2093,Z2093⟩,⟨(R Z2865 u64 64),Z6822,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z812,(R Z4735 u84 84),Z812,Z812⟩,⟨Z1579,Z5268,Z1579,Z1579⟩,⟨(R u45 Z2301 45),(R (R Z5869 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3141 109),(R Z7247 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3207 u94 94),(R Z7308 u16 16),(R u65 Z19 65)⟩,⟨Z883,(R Z4786 u84 84),Z883,Z883⟩,⟨(R u87 Z1612 87),Z5305,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2327 109),(R Z6028 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3451,(R Z7410 u64 64),(R Z193 u84 84)⟩,⟨(R u87 Z1184 87),(R Z4910 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1851,(R Z5408 u84 84),Z1851,Z1851⟩,⟨(R u49 Z2525 49),Z6372,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z406,Z3716,(R Z7560 u64 64),Z406⟩,⟨(R u30 Z1318 30),(R Z5065 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2044,Z5693,Z2044,Z2044⟩,⟨(R u22 Z2754 22),(R Z6698 u64 64),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z607,Z4204,(R Z7758 u64 64),Z607⟩,⟨(R Z1462 u124 124),(R Z5177 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2202,Z5785,Z2202,Z2202⟩,⟨Z2887,(R Z6877 u64 64),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3258,(R (R Z7331 u16 16) u64 64),(R u1 Z37 1)⟩,⟨(R u87 Z980 87),(R (R Z4835 u60 60) u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1659,(R Z5350 u84 84),Z1659,Z1659⟩,⟨(R u109 Z2360 109),Z6186,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),Z3503,Z7430,(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨Z1201,(R Z4947 u84 84),Z1201,Z1201⟩,⟨Z1881,Z5603,Z1881,Z1881⟩,⟨(R u113 Z2557 113),Z6434,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z488,Z3794,(R Z7617 u64 64),Z488⟩,⟨Z1347,(R (R Z5087 u78 78) u84 84),Z1347,Z1347⟩,⟨Z2061,Z5718,Z2061,Z2061⟩,⟨Z2815,(R Z6773 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u45 Z634 45),Z4456,Z7838,(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),(R Z5198 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2229 107),Z5818,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2971,Z7116,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3312 u124 124),(R Z7356 u16 16),(R u1 Z89 1)⟩,⟨Z1002,Z4857,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5368 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6266 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u87 Z342 87),Z3581,Z7469,(R u87 Z342 87)⟩,⟨Z1254,Z5012,Z1254,Z1254⟩,⟨Z1939,Z5638,Z1939,Z1939⟩,⟨Z2626,Z6478,Z2626,Z2626⟩⟩,⟨⟨(R u43 Z525 43),Z3848,Z7662,(R u43 Z525 43)⟩,⟨Z1383,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1383,Z1383⟩,⟨Z2081,Z5745,Z2081,Z2081⟩,⟨Z2841,Z6796,Z2841,Z2841⟩⟩,⟨⟨Z755,(R (R Z4580 u60 60) u124 124),Z755,Z755⟩,⟨(R u30 (R u22 Z1533 22) 30),Z5251,(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u43 Z2247 43),(R (R Z5850 u60 60) u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),Z7191,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z160,Z3359,(R (R Z7387 u16 16) u64 64),Z160⟩,⟨(R u30 (R u22 Z1100 22) 30),Z4878,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1780,(R Z5384 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2508 113),Z6312,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3653,Z7496,(R u70 Z382 70)⟩,⟨Z1301,Z5038,Z1301,Z1301⟩,⟨(R u70 Z1987 70),(R (R Z5660 u60 60) u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u49 Z2688 49),Z6608,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z587 u16 16),(R Z3986 u84 84),(R Z7681 u64 64),(R Z587 u16 16)⟩,⟨Z1414,(R Z5156 u78 78),Z1414,Z1414⟩,⟨Z2099,(R (R Z5765 u60 60) u124 124),Z2099,Z2099⟩,⟨Z2869,Z6826,Z2869,Z2869⟩⟩,⟨⟨Z822,Z4744,Z822,Z822⟩,⟨Z1588,(R (R Z5274 u60 60) u124 124),Z1588,Z1588⟩,⟨(R u45 Z2310 45),(R Z5966 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3150 109),Z7283,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R Z7316 u16 16),(R u65 Z23 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R Z4790 u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u87 Z1616 87),(R (R Z5310 u60 60) u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2331 45),Z6118,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3462,Z7415,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1188 87),(R Z4915 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1859,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z6402,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3735,Z7568,(R u65 Z440 65)⟩,⟨Z1322,(R Z5071 u78 78),Z1322,Z1322⟩,⟨Z2049,Z5700,Z2049,Z2049⟩,⟨Z2768,(R Z6710 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z611,(R (R Z4244 u60 60) u124 124),(R Z7802 u64 64),Z611⟩,⟨Z1466,(R Z5182 u78 78),Z1466,Z1466⟩,⟨Z2206,Z5791,Z2206,Z2206⟩,⟨Z2891,(R Z7053 u16 16),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3263,(R Z7336 u16 16),(R u1 Z44 1)⟩,⟨Z990,Z4839,Z990,Z990⟩,⟨Z1669,(R Z5356 u84 84),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6232 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z309,Z3519,Z7434,Z309⟩,⟨(R u22 Z1215 22),Z4985,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z1886,Z5618,Z1886,Z1886⟩,⟨(R u49 Z2576 49),Z6442,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z500,Z3823,(R Z7626 u64 64),Z500⟩,⟨(R Z1354 u94 94),(R Z5118 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2065,Z5724,Z2065,Z2065⟩,⟨Z2819,(R (R Z6778 u16 16) u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u109 Z663 109),Z4472,Z7843,(R u109 Z663 109)⟩,⟨Z1518,(R Z5203 u84 84),Z1518,Z1518⟩,⟨(R u107 Z2234 107),(R (R Z5825 u60 60) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2982,(R Z7169 u64 64),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3316 u124 124),(R Z7360 u16 16),(R u65 Z116 65)⟩,⟨Z1006,Z4863,Z1006,Z1006⟩,⟨Z1755,(R Z5372 u84 84),Z1755,Z1755⟩,⟨Z2481,(R Z6278 u16 16),Z2481,Z2481⟩⟩,⟨⟨Z348,Z3614,Z7475,Z348⟩,⟨Z1278,(R (R Z5018 u60 60) u124 124),Z1278,Z1278⟩,⟨(R Z1965 u6 6),(R (R Z5644 u60 60) u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2650 u60 60),Z6488,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),Z3868,Z7667,(R u107 Z545 107)⟩,⟨Z1390,(R Z5139 u78 78),Z1390,Z1390⟩,⟨Z2085,Z5749,Z2085,Z2085⟩,⟨Z2847,(R Z6805 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z773,Z4674,Z773,Z773⟩,⟨(R u30 (R u22 Z1537 22) 30),Z5256,(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u107 Z2270 107),Z5856,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3047 u124 124),Z7215,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z165,Z3393,(R Z7392 u16 16),Z165⟩,⟨(R u22 Z1108 22),Z4885,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u43 Z1789 43),(R Z5388 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),Z6328,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z388,Z3672,Z7504,Z388⟩,⟨Z1306,Z5046,Z1306,Z1306⟩,⟨Z1996,Z5667,Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R Z6628 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4022,(R Z7686 u64 64),(R Z591 u16 16)⟩,⟨Z1419,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5770,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2875,Z6843,Z2875,Z2875⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4752 u78 78) u84 84),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u87 Z1600 87),(R (R Z5282 u60 60) u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2314 109),Z5978,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u30 Z3165 30),(R Z7295 u16 16),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3235 u64 64),(R Z7321 u16 16),(R u65 Z27 65)⟩,⟨(R Z934 u86 86),(R Z4794 u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1625,(R Z5341 u84 84),Z1625,Z1625⟩,⟨(R u45 Z2335 45),Z6140,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3467,Z7420,(R u65 Z232 65)⟩,⟨(R u87 Z1192 87),Z4924,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1869,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2549 113),Z6412,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z471,Z3759,Z7574,Z471⟩,⟨(R u30 Z1326 30),(R (R Z5077 u78 78) u84 84),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2053,(R (R Z5706 u60 60) u124 124),Z2053,Z2053⟩,⟨Z2777,Z6736,Z2777,Z2777⟩⟩,⟨⟨Z615,(R Z4272 u84 84),Z7823,Z615⟩,⟨Z1503,(R Z5186 u78 78),Z1503,Z1503⟩,⟨(R u43 Z2221 43),Z5798,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2924 113),(R Z7064 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3298,(R Z7340 u16 16),(R u65 Z64 65)⟩,⟨Z994,Z4847,Z994,Z994⟩,⟨(R Z1673 u94 94),(R (R (R Z5360 u60 60) u84 84) u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6240 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u87 Z329 87),Z3545,Z7448,(R u87 Z329 87)⟩,⟨Z1219,Z4990,Z1219,Z1219⟩,⟨Z1890,Z5623,Z1890,Z1890⟩,⟨(R u113 Z2603 113),Z6462,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3829,Z7639,(R Z507 u78 78)⟩,⟨(R Z1359 u94 94),(R Z5123 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2069,Z5733,Z2069,Z2069⟩,⟨(R u87 Z2823 87),Z6783,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z724,(R (R Z4504 u60 60) u124 124),(R Z7848 u64 64),Z724⟩,⟨(R u30 (R u22 Z1524 22) 30),(R Z5207 u84 84),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u107 Z2238 107),(R (R Z5832 u60 60) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2992,(R Z7177 u16 16),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,(R (R Z7376 u16 16) u64 64),(R u65 Z127 65)⟩,⟨Z1042,Z4868,Z1042,Z1042⟩,⟨Z1770,(R Z5376 u84 84),Z1770,Z1770⟩,⟨Z2485,(R Z6286 u16 16),Z2485,Z2485⟩⟩,⟨⟨Z363,Z3620,(R Z7482 u64 64),Z363⟩,⟨Z1284,Z5024,Z1284,Z1284⟩,⟨Z1975,Z5648,Z1975,Z1975⟩,⟨Z2666,(R Z6532 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u107 Z554 107),Z3878,Z7673,(R u107 Z554 107)⟩,⟨Z1397,(R Z5147 u78 78),Z1397,Z1397⟩,⟨Z2089,Z5755,Z2089,Z2089⟩,⟨Z2856,Z6814,Z2856,Z2856⟩⟩,⟨⟨Z808,(R (R Z4712 u60 60) u124 124),Z808,Z808⟩,⟨Z1573,Z5263,Z1573,Z1573⟩,⟨(R u107 Z2277 107),(R (R Z5863 u60 60) u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3121 45),Z7234,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z178,Z3399,Z7398,Z178⟩,⟨(R u87 Z1176 87),(R (R Z4895 u60 60) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z1827 107),(R Z5397 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),Z6340,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 Z393 70),Z3683,Z7508,(R u70 Z393 70)⟩,⟨Z1310,Z5053,Z1310,Z1310⟩,⟨Z2018,(R (R Z5677 u60 60) u124 124),Z2018,Z2018⟩,⟨(R u113 Z2720 113),Z6662,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z596,(R (R Z4112 u60 60) u124 124),(R Z7722 u64 64),Z596⟩,⟨Z1427,(R Z5167 u78 78),Z1427,Z1427⟩,⟨Z2155,Z5774,Z2155,Z2155⟩,⟨Z2879,Z6863,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z5290,Z1604,Z1604⟩,⟨(R u109 Z2319 109),Z6000,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3186,(R Z7300 u16 16),Z3186,Z3186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3201,(R Z7305 u16 16),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4768 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1609 87),(R (R Z5300 u60 60) u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2324 109),Z6008,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3433,Z7406,(R Z190 u84 84)⟩,⟨(R u87 Z1181 87),(R (R Z4902 u60 60) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1840,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2521 113),Z6352,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z398,Z3707,(R Z7530 u64 64),Z398⟩,⟨Z1315,(R Z5060 u78 78),Z1315,Z1315⟩,⟨Z2034,(R (R Z5690 u60 60) u124 124),Z2034,Z2034⟩,⟨Z2748,(R Z6688 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z604,(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z7753 u64 64),Z604⟩,⟨Z1445,(R Z5173 u78 78),Z1445,Z1445⟩,⟨Z2197,Z5782,Z2197,Z2197⟩,⟨Z2884,Z6872,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3242,(R Z7327 u16 16),(R u65 Z32 65)⟩,⟨Z960,Z4831,Z960,Z960⟩,⟨Z1656,(R Z5347 u84 84),Z1656,Z1656⟩,⟨(R u109 Z2356 109),(R Z6170 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),Z3496,Z7427,(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨(R u87 Z1198 87),(R Z4942 u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1877,Z5596,Z1877,Z1877⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z481,Z3764,Z7593,Z481⟩,⟨Z1341,(R (R Z5083 u78 78) u84 84),Z1341,Z1341⟩,⟨Z2058,(R (R Z5714 u60 60) u124 124),Z2058,Z2058⟩,⟨(R Z2786 u86 86),(R Z6766 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4303 u60 60) u84 84) u124 124),Z7835,(R u45 Z625 45)⟩,⟨Z1509,(R Z5192 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2226 107),(R (R Z5808 u60 60) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,(R Z7081 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3306,(R Z7347 u16 16),(R u65 Z69 65)⟩,⟨Z999,Z4854,Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5365 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),(R Z6248 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z335,Z3559,Z7464,Z335⟩,⟨(R u87 Z1237 87),(R (R Z5009 u60 60) u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 Z1925 109),(R (R Z5635 u60 60) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),Z6470,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,Z3843,Z7648,Z512⟩,⟨Z1368,(R Z5128 u78 78),Z1368,Z1368⟩,⟨Z2078,Z5741,Z2078,Z2078⟩,⟨(R u87 Z2833 87),Z6790,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z750,(R (R Z4542 u60 60) u124 124),Z750,Z750⟩,⟨(R u30 Z1529 30),Z5245,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u43 Z2243 43),(R (R Z5844 u60 60) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2998 u124 124),(R (R Z7187 u16 16) u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z152,Z3339,(R Z7383 u16 16),Z152⟩,⟨(R u22 Z1096 22),(R (R Z4873 u60 60) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1777,(R Z5381 u84 84),Z1777,Z1777⟩,⟨(R u49 Z2505 49),Z6300,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3639,(R Z7488 u64 64),(R (R Z379 u6 6) u16 16)⟩,⟨Z1293,(R (R Z5033 u60 60) u124 124),Z1293,Z1293⟩,⟨(R u70 Z1984 70),Z5656,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6556,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z565,Z3884,Z7678,Z565⟩,⟨Z1411,(R Z5153 u78 78),Z1411,Z1411⟩,⟨Z2094,Z5761,Z2094,Z2094⟩,⟨(R Z2866 u64 64),Z6823,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z813,Z4740,Z813,Z813⟩,⟨Z1582,Z5270,Z1582,Z1582⟩,⟨(R u45 Z2307 45),(R (R Z5870 u60 60) u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3143 109),Z7255,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3208 u94 94),(R Z7310 u16 16),(R u65 Z20 65)⟩,⟨(R u22 Z894 22),(R Z4787 u84 84),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u87 Z1613 87),Z5306,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2328 109),(R Z6108 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z194,Z3452,Z7411,Z194⟩,⟨(R u87 Z1185 87),(R Z4911 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1853,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3719,(R Z7563 u64 64),(R u1 Z414 1)⟩,⟨(R u30 Z1319 30),(R Z5067 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2046,(R (R Z5695 u60 60) u124 124),Z2046,Z2046⟩,⟨Z2755,(R Z6700 u64 64),Z2755,Z2755⟩⟩,⟨⟨Z608,Z4208,Z7759,Z608⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5178 u78 78),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2203,(R (R Z5786 u60 60) u124 124),Z2203,Z2203⟩,⟨Z2888,(R Z6880 u64 64),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3260,(R Z7332 u16 16),(R u1 Z38 1)⟩,⟨(R u87 Z981 87),Z4836,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1660,(R Z5351 u84 84),Z1660,Z1660⟩,⟨(R u109 Z2361 109),Z6188,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),Z3505,Z7431,(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨(R u22 Z1212 22),(R (R (R Z4949 u60 60) u84 84) u124 124),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1882,(R (R Z5605 u60 60) u124 124),Z1882,Z1882⟩,⟨(R u113 Z2558 113),Z6436,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z489,Z3799,Z7619,Z489⟩,⟨Z1348,(R Z5115 u78 78),Z1348,Z1348⟩,⟨Z2062,Z5720,Z2062,Z2062⟩,⟨Z2816,(R Z6774 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4458 u60 60) u124 124),(R Z7839 u64 64),(R u109 Z657 109)⟩,⟨(R Z1515 u94 94),(R Z5199 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2230 107),Z5819,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2972 u60 60),(R Z7117 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3313 u124 124),(R Z7357 u16 16),(R u1 Z91 1)⟩,⟨Z1003,Z4858,Z1003,Z1003⟩,⟨Z1731,(R Z5369 u84 84),Z1731,Z1731⟩,⟨Z2477,(R Z6270 u16 16),Z2477,Z2477⟩⟩,⟨⟨(R u87 Z343 87),Z3585,Z7470,(R u87 Z343 87)⟩,⟨Z1255,Z5013,Z1255,Z1255⟩,⟨Z1943,Z5639,Z1943,Z1943⟩,⟨Z2628,Z6480,Z2628,Z2628⟩⟩,⟨⟨(R u43 Z530 43),Z3854,Z7663,(R u43 Z530 43)⟩,⟨Z1387,(R Z5136 u78 78),Z1387,Z1387⟩,⟨Z2082,Z5746,Z2082,Z2082⟩,⟨Z2843,Z6800,Z2843,Z2843⟩⟩,⟨⟨Z758,Z4588,Z758,Z758⟩,⟨(R u30 (R u22 Z1534 22) 30),Z5253,(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R u43 Z2249 43),(R (R Z5851 u60 60) u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3042 107),Z7192,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z161,Z3384,(R Z7388 u16 16),Z161⟩,⟨(R u22 Z1102 22),Z4879,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1781,(R Z5385 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2509 113),Z6320,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3654,Z7497,(R u70 Z383 70)⟩,⟨Z1302,(R (R Z5039 u60 60) u124 124),Z1302,Z1302⟩,⟨(R u70 Z1988 70),Z5661,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u49 Z2694 49),Z6612,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3998,Z7682,(R Z588 u16 16)⟩,⟨Z1415,(R Z5158 u78 78),Z1415,Z1415⟩,⟨Z2100,Z5766,Z2100,Z2100⟩,⟨Z2870,(R Z6828 u64 64),Z2870,Z2870⟩⟩,⟨⟨Z823,Z4745,Z823,Z823⟩,⟨Z1591,Z5275,Z1591,Z1591⟩,⟨(R u45 Z2311 45),(R Z5968 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3151 109),(R Z7286 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3226,(R Z7317 u16 16),(R u65 Z24 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z4791 u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1617,(R (R Z5311 u60 60) u124 124),Z1617,Z1617⟩,⟨(R u45 Z2332 45),Z6120,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3463,Z7417,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1189 87),(R Z4917 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1862,(R Z5413 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2530 49),Z6404,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3737,Z7570,(R u65 Z449 65)⟩,⟨Z1323,(R Z5072 u78 78),Z1323,Z1323⟩,⟨Z2050,Z5701,Z2050,Z2050⟩,⟨Z2771,(R Z6712 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z612,Z4252,(R Z7807 u64 64),Z612⟩,⟨(R u30 Z1467 30),(R Z5183 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2212 43),Z5792,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2892,(R Z7056 u16 16),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3292,(R Z7337 u16 16),(R u1 Z45 1)⟩,⟨Z991,Z4844,Z991,Z991⟩,⟨Z1670,(R Z5357 u84 84),Z1670,Z1670⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z323 u23 23),Z3521,Z7440,(R Z323 u23 23)⟩,⟨(R u22 Z1216 22),Z4986,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1887,Z5619,Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R Z6446 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z501,Z3826,Z7628,Z501⟩,⟨(R Z1355 u94 94),(R Z5119 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2066,Z5728,Z2066,Z2066⟩,⟨(R u87 Z2820 87),Z6779,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 Z664 109),Z4476,Z7844,(R u109 Z664 109)⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z5204 u84 84),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u107 Z2235 107),Z5828,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2989,(R Z7173 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,(R (R Z7361 u16 16) u64 64),(R u65 Z117 65)⟩,⟨Z1007,Z4864,Z1007,Z1007⟩,⟨Z1756,(R Z5373 u84 84),Z1756,Z1756⟩,⟨Z2482,(R Z6280 u16 16),Z2482,Z2482⟩⟩,⟨⟨Z353,Z3616,Z7476,Z353⟩,⟨Z1279,Z5019,Z1279,Z1279⟩,⟨(R Z1967 u6 6),Z5645,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2651,(R Z6490 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u107 Z547 107),Z3873,Z7668,(R u107 Z547 107)⟩,⟨Z1391,(R Z5141 u78 78),Z1391,Z1391⟩,⟨Z2086,(R (R Z5750 u60 60) u124 124),Z2086,Z2086⟩,⟨Z2850,Z6806,Z2850,Z2850⟩⟩,⟨⟨Z774,Z4676,Z774,Z774⟩,⟨(R u30 Z1538 30),Z5257,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u107 Z2272 107),(R (R Z5857 u60 60) u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3105,(R Z7226 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z172,Z3394,(R Z7393 u16 16),Z172⟩,⟨(R u30 (R u22 Z1110 22) 30),Z4887,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R u107 Z1815 107),(R Z5392 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),Z6332,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u70 Z390 70),Z3675,Z7505,(R u70 Z390 70)⟩,⟨Z1307,(R (R Z5048 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2006,Z5668,Z2006,Z2006⟩,⟨(R u113 Z2714 113),Z6638,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z592,Z4034,(R Z7687 u64 64),Z592⟩,⟨Z1421,(R Z5163 u78 78),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5771 u60 60) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2876,Z6844,Z2876,Z2876⟩⟩,⟨⟨(R Z827 u78 78),(R Z4755 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1601,Z5283,Z1601,Z1601⟩,⟨(R u109 Z2315 109),Z5980,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u30 Z3176 30),(R Z7296 u16 16),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3236 u64 64),(R Z7322 u16 16),(R u65 Z28 65)⟩,⟨Z936,(R Z4795 u84 84),Z936,Z936⟩,⟨(R u30 Z1626 30),(R Z5342 u84 84),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2336 45),Z6148,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3488,(R Z7422 u64 64),(R u65 Z237 65)⟩,⟨(R u87 Z1193 87),Z4926,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1870,(R Z5417 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2550 113),Z6418,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z472,Z3760,Z7575,Z472⟩,⟨Z1327,(R (R Z5078 u78 78) u84 84),Z1327,Z1327⟩,⟨Z2054,Z5708,Z2054,Z2054⟩,⟨(R Z2782 u86 86),Z6742,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z616,(R Z4274 u84 84),(R Z7826 u64 64),Z616⟩,⟨Z1504,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1504,Z1504⟩,⟨(R u43 Z2222 43),(R (R Z5799 u60 60) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),(R Z7065 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3299,(R Z7341 u16 16),(R u65 Z65 65)⟩,⟨Z995,Z4848,Z995,Z995⟩,⟨(R Z1674 u94 94),(R Z5361 u84 84),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z331,Z3550,Z7449,Z331⟩,⟨Z1220,Z4991,Z1220,Z1220⟩,⟨(R u45 Z1892 45),Z5627,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),Z6464,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3830,(R Z7642 u64 64),(R Z508 u78 78)⟩,⟨Z1360,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1360,Z1360⟩,⟨Z2070,Z5734,Z2070,Z2070⟩,⟨(R u87 Z2828 87),Z6786,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z746 u16 16),Z4505,(R Z7850 u64 64),(R Z746 u16 16)⟩,⟨(R u30 Z1525 30),Z5240,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2239 107),(R (R Z5835 u60 60) u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2993 u124 124),(R Z7178 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3321,(R Z7377 u16 16),(R u65 Z128 65)⟩,⟨(R Z1068 u23 23),Z4869,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1771,(R Z5377 u84 84),Z1771,Z1771⟩,⟨Z2486,(R (R Z6290 u16 16) u64 64),Z2486,Z2486⟩⟩,⟨⟨Z372,Z3632,Z7483,Z372⟩,⟨Z1286,Z5025,Z1286,Z1286⟩,⟨(R u70 Z1976 70),(R (R Z5650 u60 60) u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2675 u124 124),Z6540,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),Z3880,Z7674,(R u107 Z556 107)⟩,⟨Z1407,(R Z5148 u78 78),Z1407,Z1407⟩,⟨Z2090,Z5756,Z2090,Z2090⟩,⟨Z2859,(R Z6817 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z809,(R (R Z4722 u60 60) u124 124),Z809,Z809⟩,⟨Z1575,Z5264,Z1575,Z1575⟩,⟨(R Z2294 u124 124),(R (R Z5866 u60 60) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u109 Z3134 109),(R Z7237 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z182,Z3412,Z7399,Z182⟩,⟨(R u87 Z1177 87),Z4896,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z1828 107),(R Z5398 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z6344,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u70 Z394 70),Z3684,Z7509,(R u70 Z394 70)⟩,⟨Z1311,(R (R Z5054 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2020,Z5678,Z2020,Z2020⟩,⟨(R u113 Z2725 113),Z6664,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z597,(R (R Z4126 u78 78) u84 84),(R Z7726 u64 64),Z597⟩,⟨Z1430,(R Z5168 u78 78),Z1430,Z1430⟩,⟨Z2175,(R (R Z5776 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2880,(R Z6868 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,Z5293,Z1605,Z1605⟩,⟨(R u109 Z2320 109),Z6004,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3189,(R Z7301 u16 16),Z3189,Z3189⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36842 ok36842)
